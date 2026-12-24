#!/usr/bin/env python3
"""Clean-room audit for final proximity-prize declarations (#121).

This is a post-build audit, like scripts/axiom_audit.py. It imports the modules
listed in scripts/proximity_prize_cleanroom_targets.txt, runs `#check` and
`#print axioms` for active declarations, and fails if:

  * Lean cannot import/check the declarations,
  * any declaration depends on axioms outside
    {propext, Classical.choice, Quot.sound},
  * the signature contains residual-style hypotheses before the final
    conclusion, or
  * the result mentions only a namesake of the configured predicate in another
    namespace, or
  * the expected conclusion token occurs only in a binder or arrow premise
    (including one nested inside the result type), or only under an odd
    number of negations (`¬ P` proves the opposite of the prize predicate), or
  * the final conclusion token appears earlier in the signature, which catches
    goal-equivalent assumptions such as `(h : mcaPrize domain) -> mcaPrize domain`.

Pending manifest entries document future #120 prize-apex targets and are skipped
until their declarations are added.
"""

from __future__ import annotations

import argparse
import re
import subprocess
import sys
import tempfile
from dataclasses import dataclass
from pathlib import Path

from forbidden_tokens import canonical_name
from lean_lexer import COMP, ID_REST

ALLOWED_AXIOMS = {"propext", "Classical.choice", "Quot.sound"}
DEFAULT_MANIFEST = Path(__file__).resolve().parent / "proximity_prize_cleanroom_targets.txt"
REPO_ROOT = Path(__file__).resolve().parent.parent

# Lean prints `#print axioms foo'` as `'foo'' depends on ...`: a name may end in
# primes, so take the shortest same-line name before the closing quote. A quoted
# axiom component may itself contain "]" or "," (e.g. «custom]axiom»,
# «custom,axiom»); stopping or splitting there would hide or invent axioms.
# Lean wraps long reports (as scripts/axiom_audit.py already handles): the
# break can fall inside `depends on axioms:` or before the `[`, so the tokens
# are joined by arbitrary whitespace, not single spaces. Matching only the
# unwrapped spelling dropped a wrapped report entirely and failed the audit
# with "no axiom report produced" for a declaration Lean had reported on.
DEP_RE = re.compile(
    r"(?<!\S)'([^\n]+?)'\s+depends\s+on\s+axioms\s*:\s*\[((?:«[^»]*»|[^\]])*)\]")
NODEP_RE = re.compile(
    r"(?<!\S)'([^\n]+?)'\s+does\s+not\s+depend\s+on\s+any\s+axioms")


def split_axiom_list(text: str) -> set[str]:
    """Split a printed axiom list on commas outside «…» quoted components."""
    parts: list[str] = []
    current: list[str] = []
    quoted = False
    for char in text:
        if char == "«":
            quoted = True
        elif char == "»":
            quoted = False
        if char == "," and not quoted:
            parts.append("".join(current))
            current = []
        else:
            current.append(char)
    parts.append("".join(current))
    return {part.strip() for part in parts if part.strip()}

RESIDUAL_PATTERNS = [
    re.compile(r"\b[A-Za-z0-9_.']*[Rr]esidual[A-Za-z0-9_.']*\b"),
    re.compile(r"\b[A-Za-z0-9_.']*_residual[A-Za-z0-9_.']*\b"),
    re.compile(r"[\(\{\[][^)\}\]]*:\s*Prop[\)\}\]]"),
]


@dataclass(frozen=True)
class Entry:
    status: str
    module: str
    decl: str
    conclusion: str
    extra_forbidden: tuple[str, ...]
    line_no: int


def parse_manifest(path: Path) -> list[Entry]:
    entries: list[Entry] = []
    # utf-8-sig: a BOM saved by an editor is not part of the first
    # status field; read as plain utf-8 it made that entry fail the
    # status check (the trap axiom_audit.py already handles for its
    # manifest). Split on "\n" only: splitlines() also breaks on
    # \f, \v, \x85, \u2028, ... -- all of which a \u00ab...\u00bb quoted
    # name component may contain -- cutting such an entry in two and
    # reporting an unterminated quoted component.
    for idx, raw in enumerate(
            path.read_text(encoding="utf-8-sig").split("\n"), start=1):
        line = raw.strip()
        if not line or line.startswith("#"):
            continue
        parts = []
        current = []
        quoted = False
        for char in line:
            if char == "\u00ab":
                quoted = True
            elif char == "\u00bb":
                quoted = False
            if char.isspace() and not quoted:
                if current:
                    parts.append("".join(current))
                    current = []
            else:
                current.append(char)
        if quoted:
            raise ValueError(f"{path}:{idx}: unterminated quoted component")
        if current:
            parts.append("".join(current))
        if len(parts) < 4:
            raise ValueError(f"{path}:{idx}: expected at least 4 fields")
        status, module, decl, conclusion, *extra = parts
        if status not in {"active", "pending"}:
            raise ValueError(f"{path}:{idx}: status must be active or pending")
        entries.append(
            Entry(
                status=status,
                module=module,
                decl=decl,
                conclusion=conclusion,
                extra_forbidden=tuple(extra),
                line_no=idx,
            )
        )
    return entries


def build_probe(entries: list[Entry]) -> str:
    modules = sorted({entry.module for entry in entries})
    lines = [f"import {module}" for module in modules]
    lines.extend(
        [
            "set_option pp.universes false",
            "set_option pp.all false",
            "set_option pp.fullNames true",
            "",
        ]
    )
    for entry in entries:
        lines.append(f"#check {entry.decl}")
        lines.append(f"#print axioms {entry.decl}")
    return "\n".join(lines) + "\n"


def missing_local_modules(entries: list[Entry], root: Path = REPO_ROOT) -> list[str]:
    """Catch moved repository modules before a dry run claims a valid manifest."""
    failures: list[str] = []
    for module in sorted({entry.module for entry in entries if entry.status == "active"}):
        canonical = _canonical_name(module)
        parts = []
        index = 0
        while index < len(canonical):
            if canonical[index] == "«":
                end = canonical.find("»", index + 1)
                if end < 0:
                    parts = canonical.split(".")
                    break
                parts.append(canonical[index + 1:end])
                index = end + 1
            else:
                end = canonical.find(".", index)
                end = len(canonical) if end < 0 else end
                parts.append(canonical[index:end])
                index = end
            if index < len(canonical) and canonical[index] == ".":
                index += 1
        if parts and parts[0] in {"ArkLib", "Research"}:
            source = root.joinpath(*parts[:-1], parts[-1] + ".lean")
            if not source.is_file():
                failures.append(f"active module {module}: source file does not exist")
    return failures


def run_lean(src: str, timeout: int) -> tuple[int, str]:
    with tempfile.NamedTemporaryFile("w", encoding="utf-8", suffix=".lean", delete=False) as tf:
        tf.write(src)
        tmp = Path(tf.name)
    try:
        proc = subprocess.run(
            ["lake", "env", "lean", str(tmp)],
            capture_output=True,
            text=True,
            encoding="utf-8",
            timeout=timeout,
        )
        return proc.returncode, proc.stdout + proc.stderr
    finally:
        tmp.unlink(missing_ok=True)


def _canonical_name(name: str) -> str:
    return canonical_name(name).removeprefix("_root_.")


def _name_regex(name: str) -> str:
    """Regex for `name` that matches each component with or without guillemets.

    `_canonical_name` drops redundant guillemets, but Lean prints a keyword
    component quoted (`Ns.«sorry»`, `«with»`), so the canonical spelling alone
    would not match the printed name.
    """
    parts = []
    for component in re.findall(COMP, _canonical_name(name)):
        escaped = re.escape(component)
        parts.append(escaped if component.startswith("«")
                     else f"(?:«{escaped}»|{escaped})")
    return r"\.".join(parts)


def parse_axioms(output: str) -> dict[str, set[str]]:
    reported: dict[str, set[str]] = {}
    for match in DEP_RE.finditer(output):
        axioms = {_canonical_name(axiom)
                  for axiom in split_axiom_list(match.group(2))}
        # Retain every observed dependency when imported diagnostics repeat a
        # report; a clean line must not overwrite a forbidden dependency.
        reported.setdefault(_canonical_name(match.group(1)), set()).update(axioms)
    for match in NODEP_RE.finditer(output):
        reported.setdefault(_canonical_name(match.group(1)), set())
    return reported


def quoted_text_mask(text: str, keep_identifiers: bool = False) -> str:
    """Blank quoted identifier and string contents, preserving character offsets.

    Lean prints strings, character literals and guillemet identifiers in signatures.
    Their contents do not carry binder delimiters; identifier primes remain live.
    With `keep_identifiers`, guillemet identifiers are kept so they can be matched
    as names; string and character literals are still blanked.
    """
    chars = list(text)
    index = 0
    while index < len(text):
        start = index
        if text[index] == "«":
            end = text.find("»", index + 1)
            index = len(text) if end < 0 else end + 1
            if keep_identifiers:
                continue
        elif text[index] == "'" and (
            index == 0 or not (text[index - 1].isalnum() or text[index - 1] in "_'")
        ):
            literal = re.match(
                r"'(?:[^\\'\n]|\\(?:[\\'\"ntr]|x[0-9a-fA-F]{2}|u[0-9a-fA-F]{4}))'",
                text[index:],
            )
            if literal is None:
                index += 1
                continue
            index += literal.end()
        elif text[index] == '"':
            index += 1
            while index < len(text):
                if text[index] == "\\":
                    index += 2
                elif text[index] == '"':
                    index += 1
                    break
                else:
                    index += 1
        elif text[index] == "r" and (
            index == 0 or not (text[index - 1].isalnum() or text[index - 1] in "_'")
        ):
            quote = index + 1
            while quote < len(text) and text[quote] == "#":
                quote += 1
            if quote == len(text) or text[quote] != '"':
                index += 1
                continue
            closing = '"' + "#" * (quote - index - 1)
            end = text.find(closing, quote + 1)
            index = len(text) if end < 0 else end + len(closing)
        else:
            index += 1
            continue
        chars[start:min(index, len(text))] = " " * (min(index, len(text)) - start)
    return "".join(chars)


def top_level_positions(text: str, token: str) -> list[int]:
    """Locate delimiters outside printed Lean binder/type brackets."""
    closers: list[str] = []
    brackets = {"(": ")", "{": "}", "[": "]", "⦃": "⦄", "⟨": "⟩"}
    positions: list[int] = []
    live = quoted_text_mask(text)
    for index, char in enumerate(live):
        if char in brackets:
            closers.append(brackets[char])
        elif closers and char == closers[-1]:
            closers.pop()
        elif not closers and live.startswith(token, index):
            positions.append(index)
    return positions


def conclusion_boundary(signature: str) -> int | None:
    """Find the result after declaration binders and top-level arrow premises.

    Parenthesized result types are unwrapped before following arrows. Arrows
    inside argument types remain part of those arguments, not premise separators.
    This is a syntactic check of Lean's printed signature, not a semantic proof.
    """
    colons = top_level_positions(signature, ":")
    if not colons:
        return None
    start = colons[0] + 1
    end = len(signature)
    while True:
        while start < end and signature[start].isspace():
            start += 1
        while end > start and signature[end - 1].isspace():
            end -= 1
        result = signature[start:end]
        if result.startswith("(") and result.endswith(")"):
            # An outer pair encloses the whole type only if its first closing
            # parenthesis is at the end; `(P) → (Q)` must not be unwrapped.
            depth = 0
            for index, char in enumerate(quoted_text_mask(result)):
                if char == "(":
                    depth += 1
                elif char == ")":
                    depth -= 1
                    if depth == 0:
                        break
            if index == len(result) - 1:
                start += 1
                end -= 1
                continue
        arrows = top_level_positions(result, "→")
        if not arrows:
            return start
        start += arrows[-1] + 1


def in_conclusion_position(live: str, position: int) -> bool:
    """Reject premises, binder types, and weakened logical result positions.

    `live` is the quote-masked result text. Walking outward from `position`
    through each enclosing bracket group, the occurrence is a premise if an arrow
    follows it at that level, and a binder type if a `:` precedes it at that
    level with no `,`, `;`, `=>` or `↦` in between. A `:=` value (a `let`
    value, a binder default, a named argument, or a structure-instance field)
    is likewise not a conclusion: the token is used there, not proved. For
    example `True ∧ (P → True)` and `∀ (h : P), True` do not certify `P`. Nor
    do a disjunction, a sum or a relation mentioning `P`, such as `True ∨ P`,
    `True ⊕ P` or the tautology `P ↔ P`.
    Nor does an occurrence under a head that is inhabited
    without `P` (`Decidable P`, `Option P`, `List P`, `Array P`).
    """
    brackets = {"(": ")", "{": "}", "[": "]", "⦃": "⦄", "⟨": "⟩"}
    owner: list[int] = []
    parent: dict[int, int] = {}
    stack: list[tuple[int, str]] = [(-1, "")]
    for index, char in enumerate(live):
        current = stack[-1][0]
        if char in brackets:
            owner.append(current)
            parent[index] = current
            stack.append((index, brackets[char]))
        elif len(stack) > 1 and char == stack[-1][1]:
            stack.pop()
            owner.append(stack[-1][0])
        else:
            owner.append(current)

    group, anchor = owner[position], position
    while True:
        if re.search(
            r"(?<![\w'.])(?:_root_\.)?(?:Decidable|Option|List|Array)"
            r"(?:\.\{[^}]*\})?\s*$",
            live[:anchor],
        ):
            return False
        direct = [index for index, gid in enumerate(owner) if gid == group]
        if any(index > anchor and live.startswith("→", index) for index in direct):
            return False
        # A preceding arrow or quantifier comma starts a new body. A later
        # quantifier comma puts the remaining text in a different body (as in
        # `P ∧ ∀ n, Q n ∨ R n`), not in the connective containing this P.
        start = max((index for index in direct if index < anchor
                     and live[index] in "→,"), default=-1)
        end = min((index for index in direct if index > anchor
                   and live[index] == ","), default=len(live))
        scope = [index for index in direct if start < index < end]
        if any(live[index] in "∨↔⊕" for index in scope):
            return False
        # An odd number of negations applying to this occurrence proves the
        # opposite of the prize predicate (`¬ P`, `True ∧ ¬ P`,
        # `¬ (P ∧ True)`, `¬ ∀ n, P n`), not the predicate. Scan the prefix
        # at this bracket level tracking polarity: a negation in prefix
        # position flips it, a quantifier comma carries it into the body
        # (so `∀ n, ¬ ∀ m, P m` and `¬ ∀ n, True ∧ P n` stay negated),
        # while `∧`/`→` restart from the polarity at the start of the
        # current body (so `¬ Q ∧ P` and `¬ Q → P` keep their conclusion)
        # and negations inside a binder type (`∀ h : ¬ Q, P`) never apply.
        polarity = body_polarity = 0
        in_binder = False
        prefix = True
        for index in direct:
            if index >= anchor:
                break
            char = live[index]
            if char in ",;":
                body_polarity = polarity
                in_binder = False
                prefix = True
            elif in_binder:
                continue
            elif char == "¬" and prefix:
                polarity ^= 1
            elif char in "∀∃" and prefix:
                in_binder = True
            elif char in "∧→":
                polarity = body_polarity
                prefix = True
            elif live.startswith("=>", index) or char == "↦":
                body_polarity = polarity
                prefix = True
            elif not char.isspace():
                prefix = False
        if polarity:
            return False
        # Equality binds more tightly than conjunction. An equality in another
        # conjunct, e.g. `0 = 0 ∧ P`, must not hide a real prize conclusion.
        left = max((index for index in scope if index < anchor
                    and live[index] == "∧"), default=start)
        right = min((index for index in scope if index > anchor
                     and live[index] == "∧"), default=end)
        if any(live[index] == "≠" or (live[index] == "="
               and (index == 0 or live[index - 1] != ":")
               and not live.startswith("=>", index))
               for index in scope if left < index < right):
            return False
        for index in reversed([index for index in direct if index < anchor]):
            if live[index] in ",;" or live.startswith("=>", index) or live[index] == "↦":
                break
            if live.startswith(":=", index):
                # A `:=` value is used, not proved: a `let` value, a binder
                # default, a named argument, or a structure-instance field.
                return False
            if live[index] == ":":
                return False
        if group == -1:
            return True
        group, anchor = parent[group], group


# `¬True` / `Not True` is `False` spelled differently, and `Empty` / `PEmpty`
# / `Fin 0` are empty types: a hypothesis of any of these types is exactly as
# vacuous, in binder, premise and forall positions alike.
_VACUOUS_TYPE = r"(?:False|¬\s*True|Not\s+True|Empty|PEmpty|Fin\s+0)"
_VACUOUS_TYPE_RE = re.compile(_VACUOUS_TYPE)


def _is_vacuous_type(text: str) -> bool:
    """Whether a hypothesis type is uninhabited by construction.

    A conjunction or product with a vacuous conjunct/factor
    (``False ∧ True``, ``Q ∧ ¬True``, ``Empty × Nat``) is the same
    laundering as the bare vacuous type. A top-level comma, arrow,
    disjunction or iff changes the meaning
    (``∀ x : Empty, True ∧ False`` is true, ``False ∨ True`` is
    inhabited), so those shapes are never judged vacuous here.
    """
    text = text.strip()
    if _VACUOUS_TYPE_RE.fullmatch(text):
        return True
    if text.startswith("(") and text.endswith(")"):
        depth = 0
        for index, char in enumerate(quoted_text_mask(text)):
            if char == "(":
                depth += 1
            elif char == ")":
                depth -= 1
                if depth == 0:
                    break
        if index == len(text) - 1:
            return _is_vacuous_type(text[1:-1])
    # Lean binds = and ≠ more tightly than ∧ and ×. In particular
    # n = 0 ∧ False has a vacuous second conjunct. Grouped equalities
    # such as (False ∧ True) = False have no top-level conjunction.
    if any(top_level_positions(text, token)
           for token in (",", "→", "↔")):
        return False
    for token in ("⊕", "∨"):
        separators = top_level_positions(text, token)
        if separators:
            bounds = [-1, *separators, len(text)]
            return all(_is_vacuous_type(text[bounds[i] + 1:bounds[i + 1]])
                       for i in range(len(bounds) - 1))
    separators = sorted(top_level_positions(text, "∧")
                        + top_level_positions(text, "×"))
    if not separators:
        return False
    bounds = [-1, *separators, len(text)]
    return any(_is_vacuous_type(text[bounds[i] + 1:bounds[i + 1]])
               for i in range(len(bounds) - 1))


def _vacuous_binders(text: str) -> bool:
    """Inspect complete declaration or forall binders, never a nested argument."""
    brackets = {"(": ")", "{": "}", "[": "]", "⦃": "⦄"}
    index = 0
    while index < len(text):
        if text[index].isspace():
            index += 1
            continue
        if text[index] == ",":
            break
        if text[index] not in brackets:
            # Bare forall binder, including multiple names sharing a type.
            rest = text[index:]
            commas = top_level_positions(rest, ",")
            segment = rest[:commas[0]] if commas else rest
            colons = top_level_positions(segment, ":")
            return bool(colons) and _is_vacuous_type(segment[colons[0] + 1:])
        start, depth = index, 1
        index += 1
        while index < len(text) and depth:
            if text[index] in brackets:
                depth += 1
            elif text[index] in brackets.values():
                depth -= 1
            index += 1
        content = text[start + 1:index - 1]
        colons = top_level_positions(content, ":")
        if _is_vacuous_type(content[colons[0] + 1:] if colons else content):
            return True
    return False


def false_hypothesis(live_signature: str, boundary: int, conclusion_start: int) -> bool:
    """A False (or ¬True) binder, arrow premise, or forall binder is vacuous.

    ``(h : False) : P``, ``False → P``, and ``∀ (h : False), P`` are all
    provable without establishing ``P``, so they must not certify a prize
    declaration. A binder whose type merely mentions False, such as
    ``(h : False → True)``, is not a False hypothesis and stays allowed.
    """
    colons = top_level_positions(live_signature, ":")
    if not colons:
        return False
    if _vacuous_binders(live_signature[:colons[0]]):
        return True
    result = live_signature[boundary:conclusion_start]
    if any(_vacuous_binders(result[m.end():]) for m in re.finditer("∀", result)):
        return True
    premises = live_signature[colons[0] + 1:boundary]
    arrows = top_level_positions(premises, "→")
    starts = [0] + [arrow + 1 for arrow in arrows]
    ends = arrows + [len(premises)]
    for start, end in zip(starts, ends[:-1]):
        premise = premises[start:end].strip()
        # Lean can print P → ∀ (n : Nat), Q n → R n. Both the binder
        # and Q n are assumptions. A quantified type in parentheses,
        # e.g. (∀ n : Empty, False) → R, is itself the assumption.
        while premise.startswith("∀"):
            commas = top_level_positions(premise, ",")
            if not commas:
                break
            if _vacuous_binders(premise[1:commas[0]]):
                return True
            premise = premise[commas[0] + 1:].lstrip()
        if _is_vacuous_type(premise):
            return True
    return False


def token_pattern(token: str) -> re.Pattern[str]:
    """Match a whole Lean name, including its namespace components.

    The probe prints full names and the manifest pins the intended constants.
    A dot is part of a name: neither `Other.P` nor `P.Other` certifies `P`.
    """
    return re.compile(
        rf"(?<![.«{ID_REST}]){_name_regex(token)}(?![.»{ID_REST}])")


def check_signature(entry: Entry, output: str) -> list[str]:
    pattern = re.compile(
        rf"(?m)^{_name_regex(entry.decl)}(?![.{ID_REST}])\s*(.*?)"
        # The report terminating the signature may itself be wrapped
        # (and a primed name prints as `'foo''`), so allow arbitrary
        # whitespace before `depends` / `does not`.
        rf"(?=\n'[^\n]+?'\s+(?:depends|does\s+not)|\Z)",
        re.S,
    )
    match = pattern.search(output)
    if not match:
        return [f"{entry.decl}: no #check signature found"]

    signature = " ".join(match.group(1).split())
    boundary = conclusion_boundary(signature)
    if boundary is None:
        return [f"{entry.decl}: no declaration result type found in #check signature"]
    live_signature = quoted_text_mask(signature)
    # Same offsets as `live_signature`, but guillemet names stay matchable.
    name_signature = quoted_text_mask(signature, keep_identifiers=True)
    live_result = live_signature[boundary:]
    conclusion_match = next(
        (
            found
            for found in token_pattern(entry.conclusion).finditer(name_signature, boundary)
            if in_conclusion_position(live_result, found.start() - boundary)
        ),
        None,
    )
    if conclusion_match is None:
        return [
            f"{entry.decl}: conclusion token {entry.conclusion!r} not found in a "
            "conclusion position of the result type"
        ]

    before_predicate = live_signature[:conclusion_match.start()]
    failures: list[str] = []
    if false_hypothesis(live_signature, boundary, conclusion_match.start()):
        failures.append(
            f"{entry.decl}: conclusion follows from a False hypothesis"
        )
    if token_pattern(entry.conclusion).search(name_signature[:boundary]):
        failures.append(
            f"{entry.decl}: conclusion token {entry.conclusion!r} appears in hypotheses"
        )

    for regex in RESIDUAL_PATTERNS:
        residual_match = regex.search(before_predicate)
        if residual_match:
            failures.append(
                f"{entry.decl}: forbidden residual/Prop hypothesis token "
                f"{residual_match.group(0)!r}"
            )

    for token in entry.extra_forbidden:
        if token_pattern(token).search(name_signature[:conclusion_match.start()]):
            failures.append(f"{entry.decl}: forbidden manifest token {token!r} in hypotheses")
    return failures


def main() -> int:
    parser = argparse.ArgumentParser()
    parser.add_argument("--manifest", type=Path, default=DEFAULT_MANIFEST)

    def positive_timeout(value: str) -> int:
        timeout = int(value)
        if timeout <= 0:
            raise argparse.ArgumentTypeError("timeout must be positive")
        return timeout

    parser.add_argument("--timeout", type=positive_timeout, default=1800)
    parser.add_argument(
        "--dry-run",
        action="store_true",
        help="parse the manifest and report active/pending entries without running Lean",
    )
    args = parser.parse_args()

    try:
        entries = parse_manifest(args.manifest)
    except Exception as exc:
        print(f"clean-room audit: manifest error: {exc}", file=sys.stderr)
        return 1

    active = [entry for entry in entries if entry.status == "active"]
    pending = [entry for entry in entries if entry.status == "pending"]
    missing_modules = missing_local_modules(entries)
    if missing_modules:
        print("\n".join(missing_modules), file=sys.stderr)
        print("clean-room audit: active manifest imports are invalid", file=sys.stderr)
        return 1

    if args.dry_run:
        print(f"clean-room audit manifest: {len(active)} active, {len(pending)} pending")
        for entry in active:
            print(f"ACTIVE {entry.decl} -> {entry.conclusion}")
        for entry in pending:
            print(f"PENDING {entry.decl} -> {entry.conclusion}")
        return 0

    if not active:
        print("clean-room audit: no active entries", file=sys.stderr)
        return 1

    try:
        rc, output = run_lean(build_probe(active), args.timeout)
    except (OSError, ValueError, subprocess.TimeoutExpired) as error:
        # A missing lake executable, non-UTF-8 output, or a probe timeout
        # is a clean audit failure naming the cause, not a traceback.
        print(f"clean-room audit: cannot run lake env lean: {error}",
              file=sys.stderr)
        return 1
    if rc != 0:
        print(output[:4000], file=sys.stderr)
        print("clean-room audit: Lean probe failed", file=sys.stderr)
        return 1

    reported = parse_axioms(output)
    failures: list[str] = []
    for entry in active:
        if _canonical_name(entry.decl) not in reported:
            failures.append(f"{entry.decl}: no axiom report produced")
        else:
            extra_axioms = reported[_canonical_name(entry.decl)] - ALLOWED_AXIOMS
            if extra_axioms:
                failures.append(f"{entry.decl}: forbidden axioms {sorted(extra_axioms)}")
        failures.extend(check_signature(entry, output))

    if failures:
        print("\n".join(failures), file=sys.stderr)
        print(f"\nCLEAN-ROOM AUDIT FAILED: {len(failures)} violation(s)", file=sys.stderr)
        return 1

    for entry in active:
        axioms = sorted(reported.get(_canonical_name(entry.decl), set())) or ["<none>"]
        print(f"OK {entry.decl}: axioms={axioms}, conclusion={entry.conclusion}")
    if pending:
        print(f"clean-room audit: skipped {len(pending)} pending future target(s)")
    print(f"clean-room audit: all {len(active)} active declaration(s) clean")
    return 0


if __name__ == "__main__":
    sys.exit(main())
