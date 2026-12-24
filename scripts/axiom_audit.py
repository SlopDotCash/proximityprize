#!/usr/bin/env python3
"""Axiom audit over the pinned flagship list (scripts/flagship_axioms.txt).

Generates a Lean file importing each flagship module and running
`#print axioms <decl>` for every pinned declaration, compiles it through
`lake env lean`, and fails if:
  - the compile fails (e.g. a pinned declaration no longer exists),
  - any declaration depends on an axiom outside
    {propext, Classical.choice, Quot.sound} (incl. sorryAx, Lean.ofReduceBool
    from native_decide, or any custom axiom),
  - any pinned declaration is missing an axiom report,
  - the axiom inventory below fails.

Axiom inventory: the same Lean file also imports the module of every residual
axiom pinned in scripts/residual_axioms.txt and lists, from Lean's environment
metadata, every axiom constant declared in an `ArkLib` module of its import
closure, including research and extensions. Each one must be a pinned residual with
the same fully qualified name and defining module. Unlike the lexical
precheck (scripts/forbidden_tokens.py) this sees every declaration-name form and
axioms added without the `axiom` keyword (a macro, an elaborator, a native
`decide` auxiliary), but only for modules in that import closure, not for every
retained module; and it checks identity and location, while the reviewed
statement is pinned by the precheck's signature digest. A pinned axiom is a
documented assumption, not a proof.

This is strictly stronger than the compile-only gate: it catches `sorry`
(sorryAx), custom axioms, and silent statement weakening via laundered
dependencies. Run from the ArkLib checkout root after building every module
named in flagship_axioms.txt and residual_axioms.txt (`--print-modules` lists
them).
"""

from __future__ import annotations

import re
import subprocess
import sys
import tempfile
from pathlib import Path

import forbidden_tokens

ALLOWED = {"propext", "Classical.choice", "Quot.sound"}
MANIFEST = Path(__file__).resolve().parent / "flagship_axioms.txt"
RESIDUALS = Path(__file__).resolve().parent / "residual_axioms.txt"
INVENTORY_TAG = "AXIOM-INVENTORY"
AUDITED_ROOTS = ("ArkLib",)


def inventory_command(roots: tuple[str, ...] = AUDITED_ROOTS) -> str:
    """Lean command printing each axiom declared in an imported module under `roots`.

    Output lines are `AXIOM-INVENTORY<TAB><name><TAB><module>`; private names
    are printed without their `_private` prefix. Backslash, tab, newline and
    carriage return inside a name or module are escaped (`\\\\`, `\\t`, `\\n`,
    `\\r`): a quoted name component may contain any of them, and printing one
    verbatim would split or shift the fields so the row -- and the axiom --
    silently vanished from the inventory.
    """
    test = " || ".join(f"mod.getRoot == `{root}" for root in roots)
    return (
        "open Lean in\n"
        "#eval show CoreM Unit from do\n"
        "  let esc (s : String) : String :=\n"
        "    (((s.replace \"\\\\\" \"\\\\\\\\\").replace \"\\t\" \"\\\\t\")"
        ".replace \"\\n\" \"\\\\n\").replace \"\\r\" \"\\\\r\"\n"
        "  let env ← getEnv\n"
        "  let names := env.header.moduleNames\n"
        "  let data := env.header.moduleData\n"
        "  for i in [0:names.size] do\n"
        "    let mod := names[i]!\n"
        f"    if {test} then\n"
        "      for c in data[i]!.constants do\n"
        "        if c matches .axiomInfo _ then\n"
        "          let n := (Lean.privateToUserName? c.name).getD c.name\n"
        f'          IO.println s!"{INVENTORY_TAG}\\t{{esc (toString n)}}'
        f'\\t{{esc (toString mod)}}"\n'
    )


# A path component that is not a plain Lean identifier (a hyphen, a dot, a
# leading digit) or that spells a keyword is one quoted module component:
# `ArkLib/Foo.Bar.lean` defines `ArkLib.«Foo.Bar»`, not `ArkLib.Foo.Bar`.
# Joining verbatim imported a different (or unparseable) module in the
# generated audit file and never matched the inventory's module field.
_LEAN_KEYWORDS = {
    "abbrev", "all", "axiom", "by", "class", "def", "do", "else", "end",
    "example", "fun", "if", "import", "inductive", "instance", "lemma",
    "let", "match", "meta", "module", "mutual", "namespace", "noncomputable",
    "opaque", "open", "prelude", "private", "protected", "public",
    "section", "set_option", "structure", "theorem", "then", "universe",
    "variable", "where",
    "attribute", "export", "deriving", "syntax", "macro_rules", "scoped",
    "local", "notation", "notation3", "macro", "elab", "elab_rules",
    "infixl", "infixr", "infix", "prefix", "postfix", "initialize",
    "builtin_initialize", "unsafe", "partial", "nonrec", "alias",
    "declare_syntax_cat", "simproc", "seal", "unseal", "include", "omit",
    "add_decl_doc", "coinductive", "variables", "universes",
    "admit", "at", "break", "catch", "continue", "extends", "finally",
    "for", "forall", "from", "in", "rec", "repeat", "return", "sorry",
    "throw", "try", "unless", "until", "while", "with",
    "have", "show", "calc", "suffices",
}
_PLAIN_COMPONENT = re.compile(r"[A-Za-z_][A-Za-z0-9_']*\Z")


def module_of(path: str) -> str:
    """`ArkLib/A/B.lean` -> `ArkLib.A.B` (the module a pinned file defines)."""
    if not path.endswith(".lean"):
        return path
    return ".".join(
        part if _PLAIN_COMPONENT.match(part) and part not in _LEAN_KEYWORDS
        else f"«{part}»"
        for part in path[: -len(".lean")].split("/"))


def _unescape_field(field: str) -> str:
    """Inverse of the `esc` escaping in `inventory_command`."""
    out: list[str] = []
    index = 0
    while index < len(field):
        if field[index] == "\\" and index + 1 < len(field) \
                and field[index + 1] in "tnr\\":
            out.append({"t": "\t", "n": "\n", "r": "\r", "\\": "\\"}[field[index + 1]])
            index += 2
        else:
            out.append(field[index])
            index += 1
    return "".join(out)


def _canonical_name(name: str) -> str:
    return forbidden_tokens.canonical_name(name).removeprefix("_root_.")


def check_inventory(output: str, pins: dict) -> tuple[list[str], list[str]]:
    """Failures and warnings from the inventory lines in Lean's `output`."""
    # Key by (name, module), not name alone: private names are printed
    # without their `_private` prefix, so two modules can report the same
    # name, and a name-keyed dict would let the later line erase the other
    # module's axiom from the audit.
    found: set[tuple[str, str]] = set()
    failures: list[str] = []
    # Split on "\n" only: IO.println terminates rows with it, while
    # str.splitlines() also breaks on \f, \v, \x85, \u2028, ... -- all of
    # which a «…» quoted name component may contain and `esc` prints
    # verbatim, so splitlines() cut such a row in two and the axiom
    # vanished behind a malformed-line failure (the trap inject_nav and
    # revert_nav already document). A trailing "\r" is CRLF transport,
    # never part of a field (a real one is escaped as \\r).
    for line in output.split("\n"):
        line = line.removesuffix("\r")
        parts = line.split("\t")
        if parts[0] != INVENTORY_TAG:
            continue
        if len(parts) < 3:
            # A tagged row that does not parse must fail closed: dropping it
            # would drop the axiom it was reporting from the audit.
            failures.append(f"malformed axiom inventory line: {line!r}")
            continue
        # The module is the final field; rejoining the rest also keeps a
        # verbatim tab inside a quoted name component from dropping the row.
        name = _unescape_field("\t".join(parts[1:-1]))
        row = (_canonical_name(name),
               _canonical_name(_unescape_field(parts[-1])))
        if row in found:
            failures.append(
                f"{row[0]}: duplicate axiom inventory row for {row[1]}; "
                "a same-named private axiom is not the pinned residual")
        found.add(row)
    pins = {_canonical_name(fqn): pin for fqn, pin in pins.items()}
    for fqn, module in sorted(found):
        pin = pins.get(fqn)
        if pin is None:
            failures.append(f"{fqn}: axiom declared in {module} is not a residual pinned in "
                            f"scripts/residual_axioms.txt")
        elif _canonical_name(module_of(pin.file)) != module:
            failures.append(f"{fqn}: axiom declared in {module}, but its pin names {pin.file}")
    warnings = [f"{fqn}: pinned residual is not an axiom of {module_of(pin.file)} in the "
                f"built environment (discharged? remove its entry)"
                for fqn, pin in sorted(pins.items())
                if fqn not in {name for name, _module in found}]
    return failures, warnings


# Lean prints `#print axioms foo'` as `'foo'' depends on ...`: a name may end in
# primes, so take the shortest same-line name before the closing quote.
# A quoted axiom component may itself contain "]" (e.g. «custom]axiom»);
# stopping at that bracket would hide every axiom listed after it.
# Lean wraps long reports: the break can fall inside `depends on axioms:`
# or before the `[`, so the tokens are joined by arbitrary whitespace, not
# single spaces (the same wrapping check-iteration-output.py handles).
DEP_RE = re.compile(
    r"(?<!\S)'([^\n]+?)'\s+depends\s+on\s+axioms\s*:\s*\[((?:«[^»]*»|[^\]])*)\]")
NODEP_RE = re.compile(
    r"(?<!\S)'([^\n]+?)'\s+does\s+not\s+depend\s+on\s+any\s+axioms")


def split_axiom_list(text: str) -> set[str]:
    """Split a printed axiom list on commas outside «…» quoted components.

    A quoted component may contain a comma («custom,axiom»); splitting on
    every comma invented two bogus forbidden axioms from that one name.
    """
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


def main() -> int:
    if sys.argv[1:] not in ([], ["--print-modules"]):
        print("usage: axiom_audit.py [--print-modules]", file=sys.stderr)
        return 2
    entries: list[tuple[str, str]] = []
    try:
        # utf-8-sig: a BOM saved by an editor is not part of the
        # first module name; read as plain utf-8 it prefixed that
        # module (or hid the first comment line's "#"), so the
        # generated audit imported a module that does not exist
        # and failed as a compile error instead of auditing.
        manifest_text = MANIFEST.read_text(encoding="utf-8-sig")
    except (OSError, ValueError) as error:
        # ValueError covers UnicodeDecodeError: a missing or non-UTF-8
        # manifest is a clean audit failure, not a traceback.
        print(f"axiom audit: cannot read manifest {MANIFEST}: {error}",
              file=sys.stderr)
        return 1
    # "\n" only, as in check_inventory: a quoted component may contain
    # \u2028/\f, which splitlines() would treat as a line break.
    seen_declarations: dict[str, int] = {}
    for number, raw in enumerate(manifest_text.split("\n"), 1):
        line = raw.strip()
        if not line or line.startswith("#"):
            continue
        # Split at the first whitespace outside a «…» component: a quoted
        # declaration component may contain spaces (e.g.
        # `ProximityGap.«flagship bound»`), and so may a quoted module
        # component (`ArkLib.«Foo Bar»`); splitting on the first space
        # truncated the module and shifted the declaration.
        quoted = False
        split_at = None
        for index, char in enumerate(line):
            if char == "«":
                quoted = True
            elif char == "»":
                quoted = False
            elif char.isspace() and not quoted:
                split_at = index
                break
        parts = ([line[:split_at], line[split_at:].strip()]
                 if split_at is not None and line[split_at:].strip() else [])
        if len(parts) != 2:
            print(f"axiom audit: malformed manifest line: {line!r}", file=sys.stderr)
            return 1
        module, decl = parts
        # One entry pins one declaration, as in the residual manifest
        # (forbidden_tokens.load_manifest refuses a pin written twice):
        # a duplicated flagship line printed `#print axioms` twice,
        # reported the declaration OK twice and inflated the audited
        # count, hiding that the second line was meant to pin a
        # different declaration. Canonical spelling, so `«foo»`,
        # `foo` and `_root_.foo` are the same pin.
        canonical = _canonical_name(decl)
        if canonical in seen_declarations:
            print(f"axiom audit: duplicate flagship declaration {decl} "
                  f"on lines {seen_declarations[canonical]} and {number}; "
                  "one entry pins one declaration", file=sys.stderr)
            return 1
        seen_declarations[canonical] = number
        entries.append((module, decl))
    if not entries:
        print("axiom audit: empty manifest", file=sys.stderr)
        return 1
    try:
        pins, manifest_errors = forbidden_tokens.load_manifest(RESIDUALS)
    except (OSError, ValueError) as error:
        print(f"axiom audit: cannot read residual manifest {RESIDUALS}: {error}",
              file=sys.stderr)
        return 1
    if manifest_errors:
        print("\n".join(manifest_errors), file=sys.stderr)
        return 1

    modules = sorted({m for m, _ in entries} | {module_of(p.file) for p in pins.values()})
    if sys.argv[1:] == ["--print-modules"]:
        print("\n".join(modules))
        return 0
    src = "import Lean\n" + "\n".join(f"import {m}" for m in modules) + "\n\n"
    src += "\n".join(f"#print axioms {d}" for _, d in entries) + "\n"
    src += inventory_command()

    # Scratch file OUTSIDE the repo: an autosync daemon commits anything that
    # appears in the working tree, including short-lived temp files.
    with tempfile.NamedTemporaryFile("w", encoding="utf-8", suffix=".lean", delete=False) as tf:
        tf.write(src)
        tmp = Path(tf.name)
    try:
        proc = subprocess.run(
            ["lake", "env", "lean", str(tmp)],
            capture_output=True,
            text=True,
            encoding="utf-8",
            timeout=1800,
        )
    except (OSError, ValueError, subprocess.TimeoutExpired) as error:
        # A missing lake executable, non-UTF-8 output, or a compile timeout
        # should identify the failed audit step.
        print(f"axiom audit: cannot run lake env lean: {error}",
              file=sys.stderr)
        return 1
    finally:
        tmp.unlink(missing_ok=True)
    out = proc.stdout + proc.stderr
    if proc.returncode != 0:
        print(out[:4000], file=sys.stderr)
        print("axiom audit: audit file failed to compile (build every module that "
              "`python3 scripts/axiom_audit.py --print-modules` lists first)", file=sys.stderr)
        return 1

    reported: dict[str, set[str]] = {}
    for m in DEP_RE.finditer(out):
        axioms = {_canonical_name(axiom) for axiom in split_axiom_list(m.group(2))}
        # Imported diagnostics can repeat a declaration's report. No later
        # report, including a no-dependency line, may erase a forbidden axiom.
        reported.setdefault(_canonical_name(m.group(1)), set()).update(axioms)
    for m in NODEP_RE.finditer(out):
        reported.setdefault(_canonical_name(m.group(1)), set())

    failures: list[str] = []
    for _, decl in entries:
        if _canonical_name(decl) not in reported:
            failures.append(f"{decl}: no axiom report produced")
            continue
        extra = reported[_canonical_name(decl)] - ALLOWED
        if extra:
            failures.append(f"{decl}: forbidden axioms {sorted(extra)}")
    inventory_failures, inventory_warnings = check_inventory(out, pins)
    failures += inventory_failures
    if inventory_warnings:
        print("WARNING: " + "\nWARNING: ".join(inventory_warnings), file=sys.stderr)

    if failures:
        print("\n".join(failures), file=sys.stderr)
        print(f"\nAXIOM AUDIT FAILED: {len(failures)} violation(s)", file=sys.stderr)
        return 1
    for _, decl in entries:
        axs = sorted(reported[_canonical_name(decl)]) or ["<none>"]
        print(f"OK {decl}: {axs}")
    print(f"axiom audit: all {len(entries)} flagship declarations clean; every axiom of the "
          f"audited modules is one of the {len(pins)} pinned residual(s)")
    return 0


if __name__ == "__main__":
    sys.exit(main())
