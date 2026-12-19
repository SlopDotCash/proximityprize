#!/usr/bin/env -S uv run --no-project --python 3.12 python
"""Inventory source constructs that an environment-level axiom sweep cannot always see.

The scanner is deliberately lexical rather than a grep: it removes nested Lean comments,
line comments, strings, and quoted identifiers before matching exact tokens, except
identifier components that quoting does not change (`«sorryAx»` is `sorryAx`).  String
interpolation splices (`{...}` inside a non-raw string) are kept as code: a `sorry`
spliced into a string is a live hole, not literal text.  It does not
decide whether an admission is intentional.  Its job is to make source-only debt visible,
including debt in examples, default values/autoparams, and tracked files outside an import
root.
"""

from __future__ import annotations

import argparse
from collections import Counter
from dataclasses import asdict, dataclass
import json
from pathlib import Path
import re
import subprocess
import sys
from typing import Iterable

sys.path.insert(0, str(Path(__file__).resolve().parent))
import lean_lexer


ZERO_SHA = "0" * 40


@dataclass(frozen=True)
class Occurrence:
    path: str
    line: int
    column: int
    kind: str
    token: str
    source: str

    @property
    def identity(self) -> tuple[str, str, str, str]:
        """A line-number-independent identity used for baseline diffs."""
        return (self.path, self.kind, self.token, self.source)


# Admission/command keywords cannot be qualified names.  Excluding a preceding dot or
# backtick avoids counting `Foo.sorry` and name quotations such as `` `sorry``.
# Boundaries are Lean's identifier characters, not `\b`: `'`/`!`/`?` continue a
# Lean name (`isIdRest`), so `sorry!`, `example?` and `x!sorry` are ordinary
# names, not the keyword or tactic they start with.  Quoting a keyword makes it
# a name (`«sorry»`), but quoting an identifier component does not change the
# identifier: `«sorryAx»` is the `sorryAx` axiom (as `scripts/sorry_census.py`
# counts it), so the quoted spellings of the identifier targets match too.
# The `«` in the lookbehind keeps the bare `sorryAx` alternative from matching
# inside `Foo.«sorryAx»`, a qualified user name.
KEYWORD_PATTERNS = {
    "admission": re.compile(
        r"(?<![`.\w'«])(?:(?:«_root_»|_root_)\.(?:«sorryAx»|sorryAx)"
        r"|«sorryAx»|sorryAx|sorry|admit)(?![\w'!?])"),
    "example": re.compile(r"(?<![`.\w'])example(?![\w'!?])"),
    "explicit_axiom": re.compile(r"(?<![`.\w'])axiom(?![\w'!?])"),
}
# Native/compiler-trust references are intentionally report-only here. In metaprogram
# source, a token may occur inside a syntax quotation rather than execute as a tactic;
# the enforcing zero-allowlist floor remains the kernel-level axiomsweep verdict.
NATIVE_PATTERN = re.compile(
    r"(?<![`\w'«])(?:(?:«Lean»|Lean)\.(?:«ofReduceBool»|ofReduceBool"
    r"|«trustCompiler»|trustCompiler)|native_decide)(?![\w'!?])"
)
# Quoted components that stay visible to the patterns above: each is an
# identifier (or a component of one) that `«...»` leaves unchanged, unlike a
# quoted keyword such as `«sorry»`, which is an ordinary name.
_QUOTED_TARGETS = frozenset(
    {"sorryAx", "_root_", "Lean", "ofReduceBool", "trustCompiler"})


# `charLitFnAux` (scripts/lean_lexer.py): any one character (a newline too)
# or a valid escape.
_CHAR_RE = re.compile(
    r"'(?:\\(?:[\\\"'nrt]|x[0-9A-Fa-f]{2}|u[0-9A-Fa-f]{4})|[^\\])'", re.DOTALL
)
# Characters that may end a Lean identifier, so a `'` directly after one is a
# prime suffix, not a char literal opener (mirrors the ID_REST notion in
# scripts/lean_lexer.py, ASCII-only here as the audit's keyword patterns are).
_IDENTIFIER_CHARS = "ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz0123456789_'"
# Lean's `isIdRest` also admits `!` and `?` (`get!'`), and Unicode
# letter-like names are common (`α'`). A quoted name part is a complete
# component (`identFnAux` continues a name after `»` only at a dot), so
# `»` does not continue a name: in `«f»'"'`, `«f»1'"'` and `«f»r"…"`, the
# quote, digit and `r` start new tokens, mirroring `COMP` in
# scripts/lean_lexer.py. Treating `»` as a continuation made the `'` a
# prime suffix and left its `"` to open a phantom string.
_NAME_CONTINUATION = frozenset(_IDENTIFIER_CHARS + "!?")


def _continues_name(char: str) -> bool:
    """Whether a `'` right after `char` is a prime suffix, not a char literal."""
    return char in _NAME_CONTINUATION or (not char.isascii() and char.isalnum())


# A numeric literal directly before an `r` ends its token, so `1r"…"`,
# `1e5r"…"`, and `0x1r"…"` really do open a raw string (mirrors the number
# token in scripts/lean_lexer.py). An identifier ending in `r` does not.
_NUMBER_RE = re.compile(
    r"(?:0[xX][0-9A-Fa-f_]*|0[bB][01_]*|0[oO][0-7_]*"
    r"|[0-9][0-9_]*(?:\.[0-9][0-9_]*)?(?:[eE][+-]?[0-9][0-9_]*)?)"
)


def _after_name(text: str, i: int) -> bool:
    """Distinguish an identifier suffix such as x! from a prefix operator such as !."""
    if not i:
        return False
    while i and text[i - 1] in "!?":
        i -= 1
    return i > 0 and _continues_name(text[i - 1])


def _brace_balances(text: str, start: int) -> bool:
    depth = 0
    for i in range(start, len(text)):
        char = text[i]
        if char == '"':
            return False
        if char == "{":
            depth += 1
        elif char == "}":
            depth -= 1
            if depth == 0:
                return True
    return False


def mask_noncode(text: str) -> str:
    """Replace comments, strings, and quoted identifiers with spaces, preserving lines.

    The contents of a `{...}` splice inside a non-raw string literal are live
    Lean code — `s!"{sorry}"` and `throwError "{sorry}"` elaborate the spliced
    term — so they are kept, mirroring the rule in scripts/sorry_census.py.
    A bare string may be read as interpolated by Lean built-ins such as
    `throwError`, so a plain `"{sorry}"` is a (rare, harmless) false positive
    rather than a missed hole. Raw strings never interpolate, and character
    literals follow scripts/lean_lexer.py, so a `'"'` literal cannot open a
    phantom string that swallows the code after it. A `'` directly after an
    identifier character is a prime suffix of that identifier, not a char
    literal opener, so `f' '"'` cannot mask the code after it either.
    """
    out = list(text)
    n = len(text)

    def blank(index: int) -> None:
        if out[index] != "\n":
            out[index] = " "

    # Frames: ["code"], ["line"], ["block", depth], ["string", escaped],
    # ["raw", closing], ["quoted"], ["splice", brace_depth].
    stack: list[list] = [["code", None]]
    number_end = -1
    i = 0
    while i < n:
        kind, data = stack[-1]
        pair = text[i : i + 2]
        char = text[i]

        if kind == "line":
            if char == "\n":
                stack.pop()
            else:
                blank(i)
            i += 1
            continue

        if kind == "block":
            if pair == "/-":
                blank(i)
                blank(i + 1)
                stack[-1][1] += 1
                i += 2
            elif pair == "-/":
                blank(i)
                blank(i + 1)
                stack[-1][1] -= 1
                if stack[-1][1] == 0:
                    stack.pop()
                i += 2
            else:
                blank(i)
                i += 1
            continue

        if kind == "string":
            if data[0]:
                blank(i)
                data[0] = False
            elif char == "\\":
                blank(i)
                data[0] = True
            elif char == '"':
                blank(i)
                stack.pop()
            elif char == "{" and (data[1] or _brace_balances(text, i)):
                # An interpolation splice: its contents are code.
                stack.append(["splice", 1])
            else:
                blank(i)
            i += 1
            continue

        if kind == "raw":
            if text.startswith(data, i):
                for j in range(i, i + len(data)):
                    blank(j)
                i += len(data)
                stack.pop()
            else:
                blank(i)
                i += 1
            continue

        if kind == "quoted":
            blank(i)
            if char == "»":
                stack.pop()
            i += 1
            continue

        # Code, or code spliced into a string: the same lexing, except a
        # splice also tracks braces so its closing `}` returns to the string.
        if pair == "--":
            blank(i)
            blank(i + 1)
            stack.append(["line", None])
            i += 2
        elif pair == "/-":
            blank(i)
            blank(i + 1)
            stack.append(["block", 1])
            i += 2
            # Lean lexes `/--` and `/-!` as doc-comment tokens before scanning
            # the body, so a `-/` overlapping the opener (`/--/`) cannot close
            # the comment; consume the marker as part of the opener.
            if i < len(text) and text[i] in "-!":
                blank(i)
                i += 1
        elif char in "0123456789" and (
            not i or (text[i - 1] not in ".`" and not _after_name(text, i))
        ):
            # Read a whole numeric token. Looking back a fixed number of
            # characters misses long literals and hexadecimal suffixes.
            number_end = _NUMBER_RE.match(text, i).end()
            i = number_end
        elif char == "r" and (
            i == number_end or not i
            or (text[i - 1] not in ".`" and not _after_name(text, i))
        ):
            # Lean raw strings are delimited by r"...", r#"..."#, and so on.
            cursor = i + 1
            while cursor < n and text[cursor] == "#":
                cursor += 1
            if cursor < n and text[cursor] == '"':
                hashes = text[i + 1 : cursor]
                closing = '"' + hashes
                end = text.find(closing, cursor + 1)
                raw_end = n if end < 0 else end + len(closing)
                while i < raw_end:
                    blank(i)
                    i += 1
            else:
                i += 1
        elif char == '"':
            blank(i)
            stack.append(["string", [False, lean_lexer.guess_interpolated(text, i)]])
            i += 1
        elif char == "«":
            close = text.find("»", i + 1)
            if close >= 0 and text[i + 1:close] in _QUOTED_TARGETS:
                # `«sorryAx»` is `sorryAx` and `«Lean».ofReduceBool` is
                # `Lean.ofReduceBool`: keep those components (guillemets
                # included) for the patterns to match. Any other quoted
                # component, a keyword such as `«sorry»` included, is a
                # name and stays masked below.
                i = close + 1
            else:
                blank(i)
                stack.append(["quoted", None])
                i += 1
        elif char == "'":
            if i != number_end and _after_name(text, i):
                # A quote directly after an identifier character is a prime
                # suffix of that identifier (`f'`), not a char literal
                # opener: in Lean `'` is part of identifiers. Matching it
                # as a char literal could leave a `"` behind to open a
                # phantom string that swallows the code after it
                # (`f' '"'` matched `' '`, hiding a later `sorry`). After a
                # numeric token the quote is a char literal instead
                # (`1'"'`), and treating it as a prime left its `"` to open
                # the phantom string.
                i += 1
            elif text.startswith("''", i):  # not a character literal (`''` token)
                i += 1
            else:
                match = _CHAR_RE.match(text, i)
                if match:
                    while i < match.end():
                        blank(i)
                        i += 1
                else:
                    i += 1
        elif kind == "splice" and char == "{":
            stack[-1][1] += 1
            i += 1
        elif kind == "splice" and char == "}":
            stack[-1][1] -= 1
            if stack[-1][1] == 0:
                stack.pop()
            i += 1
        else:
            i += 1

    return "".join(out)


def scan_source(path: str, text: str) -> list[Occurrence]:
    masked = mask_noncode(text)
    lines = masked.splitlines()
    occurrences: list[Occurrence] = []

    patterns = list(KEYWORD_PATTERNS.items()) + [("native_trust", NATIVE_PATTERN)]
    for kind, pattern in patterns:
        for match in pattern.finditer(masked):
            # A standalone bang in `!sorry` negates a real proof hole.
            # Only skip !/? when they extend the preceding identifier.
            start = match.start()
            if start and masked[start - 1] in "!?" and _after_name(masked, start):
                continue
            line = masked.count("\n", 0, match.start()) + 1
            line_start = masked.rfind("\n", 0, match.start()) + 1
            column = match.start() - line_start + 1
            source = " ".join(lines[line - 1].strip().split())
            occurrences.append(
                Occurrence(path, line, column, kind, match.group(0), source)
            )
    return sorted(occurrences, key=lambda item: (item.path, item.line, item.column, item.kind))


def git(*args: str) -> str:
    result = subprocess.run(
        ["git", *args], check=False, text=True, encoding="utf-8",
        errors="surrogateescape", stdout=subprocess.PIPE, stderr=subprocess.PIPE
    )
    if result.returncode != 0:
        raise RuntimeError(result.stderr.strip() or f"git {' '.join(args)} failed")
    return result.stdout


def git_paths(*args: str) -> list[str]:
    # -z: without it git C-quotes non-ASCII paths ("ArkLib/Caf\303\251.lean"),
    # which then fail the .lean suffix filter and silently drop out of the audit.
    return [path for path in git(*args).split("\0") if path]


# Both inventories must cover the same roots: the worktree scan used only
# ArkLib/ while the base-ref scan also read ArkLibTest/, so base admissions
# there always reported as "removed", and the ArkLib.lean umbrella (and any
# ArkLibTest/ source) in the worktree was never inventoried at all.
SOURCE_ROOTS = ("ArkLib", "ArkLib.lean", "ArkLibTest")


def tracked_sources(ref: str | None = None) -> list[tuple[str, str]]:
    # -z: without it git C-quotes non-ASCII (and quote/backslash/newline)
    # paths under the default core.quotePath, and the quoted form does not
    # end in .lean, so such a file would be silently left out of the audit.
    if ref is None:
        paths = [
            path
            for path in git_paths("ls-files", "-z", "--", *SOURCE_ROOTS)
            if path.endswith(".lean")
        ]
        return [(path, Path(path).read_text(encoding="utf-8", errors="surrogateescape"))
                for path in sorted(paths)]

    paths = [
        path
        for path in git_paths(
            "ls-tree", "-r", "-z", "--name-only", ref, "--", *SOURCE_ROOTS)
        if path.endswith(".lean")
    ]
    return [(path, git("show", f"{ref}:{path}")) for path in sorted(paths)]


def scan_tree(ref: str | None = None) -> list[Occurrence]:
    return [
        occurrence
        for path, source in tracked_sources(ref)
        for occurrence in scan_source(path, source)
    ]


def multiset_difference(
    left: Iterable[Occurrence], right: Iterable[Occurrence]
) -> list[Occurrence]:
    """Return occurrences in left beyond the matching multiplicity in right."""
    remaining = Counter(item.identity for item in right)
    result: list[Occurrence] = []
    for item in left:
        if remaining[item.identity]:
            remaining[item.identity] -= 1
        else:
            result.append(item)
    return result


def counts(items: Iterable[Occurrence]) -> dict[str, int]:
    result = Counter(item.kind for item in items)
    return {kind: result.get(kind, 0) for kind in (*KEYWORD_PATTERNS, "native_trust")}


def code_span(text: str) -> str:
    """`text` as one Markdown code span, whatever backticks it holds.

    The report is appended to the GitHub step summary, and a source line
    can contain a backtick (a name quotation, say): interpolating it into
    a single-backtick span ended the span early and rendered the rest of
    the line as live Markdown. Use a fence longer than any backtick run
    in the text, padded so a leading/trailing backtick stays inside.
    """
    longest = max((len(run) for run in re.findall(r"`+", text)), default=0)
    if longest == 0:
        return f"`{text}`"
    fence = "`" * (longest + 1)
    return f"{fence} {text} {fence}"


def markdown_report(
    current: list[Occurrence], base: list[Occurrence] | None, base_ref: str | None
) -> str:
    current_counts = counts(current)
    lines = ["## Source trust inventory", ""]
    if base is None:
        lines.extend(["No comparison ref supplied; reporting the current tracked source tree.", ""])
        lines.extend(["| Construct | Current |", "| --- | ---: |"])
        lines.extend(f"| `{kind}` | {value} |" for kind, value in current_counts.items())
        return "\n".join(lines) + "\n"

    base_counts = counts(base)
    added = multiset_difference(current, base)
    removed = multiset_difference(base, current)
    lines.extend(
        [
            f"Compared every tracked Lean file under `ArkLib/` (including research and tests) "
            f"with {code_span(base_ref or '')}. "
            "This report is visibility, not a `sorry`-debt freeze.",
            "",
            "| Construct | Base | Current | Delta |",
            "| --- | ---: | ---: | ---: |",
        ]
    )
    for kind, value in current_counts.items():
        delta = value - base_counts[kind]
        lines.append(f"| `{kind}` | {base_counts[kind]} | {value} | {delta:+d} |")

    for heading, occurrences in (("Added", added), ("Removed", removed)):
        lines.extend(["", f"### {heading} source constructs", ""])
        if not occurrences:
            lines.append("None.")
            continue
        for item in occurrences:
            lines.append(
                f"- {code_span(item.kind)} {code_span(item.token)} at "
                f"{code_span(f'{item.path}:{item.line}:{item.column}')}: "
                f"{code_span(item.source)}"
            )
    return "\n".join(lines) + "\n"


def parse_args() -> argparse.Namespace:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--base-ref", help="Git ref to compare against")
    parser.add_argument("--json", type=Path, help="Write the full deterministic inventory")
    return parser.parse_args()


def main() -> int:
    for stream in (sys.stdout, sys.stderr):
        reconfigure = getattr(stream, "reconfigure", None)
        if reconfigure is not None:
            reconfigure(errors="surrogateescape")
    args = parse_args()
    if args.json is not None and (
            args.json.suffix.casefold() == ".lean"
            or args.json.is_symlink()
            or (args.json.exists() and (
                not args.json.is_file() or args.json.stat().st_nlink > 1))):
        # The inventory is built from the Lean sources; writing it over
        # one destroys that input, and a squatted path tracebacked only
        # after the report had printed.
        print(f"source-trust-audit: --json must be an unlinked report "
              f"file: {args.json}", file=sys.stderr)
        return 2
    base_ref = args.base_ref
    if base_ref == ZERO_SHA:
        base_ref = None
    try:
        current = scan_tree()
        base = scan_tree(base_ref) if base_ref else None
    except (OSError, RuntimeError, UnicodeError) as error:
        print(f"source-trust-audit: infrastructure failure: {error}", file=sys.stderr)
        return 2

    added = multiset_difference(current, base or []) if base is not None else []
    report = markdown_report(current, base, base_ref)
    print(report, end="")

    if args.json:
        payload = {
            "version": 1,
            "baseRef": base_ref,
            "counts": counts(current),
            "occurrences": [asdict(item) for item in current],
            "added": [asdict(item) for item in added],
            "removed": [
                asdict(item) for item in multiset_difference(base or [], current)
            ],
        }
        try:
            args.json.parent.mkdir(parents=True, exist_ok=True)
            args.json.write_text(
                json.dumps(payload, indent=2, sort_keys=True) + "\n",
                encoding="utf-8")
        except OSError as error:
            print(f"source-trust-audit: cannot write --json "
                  f"{args.json}: {error}", file=sys.stderr)
            return 2

    return 0


if __name__ == "__main__":
    raise SystemExit(main())
