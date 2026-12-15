#!/usr/bin/env python3
"""Audit emitted Lean axioms and admissions without classifying filenames as errors."""
from __future__ import annotations

import re
import sys

from forbidden_tokens import ALLOWLIST_PATH, canonical_name, load_manifest
from lean_lexer import NAME

# Lean's pretty-printer wraps long messages, so the words of a sorry warning
# or an axiom report can be split by any whitespace (including a newline) and
# a report can be indented; requiring single spaces let a wrapped report
# naming an unapproved axiom pass the audit entirely.
SORRY_WARNING = re.compile(
    r"(?m)^(?:[^\n]*:\d+:\d+:\s*|[ \t]*)?warning:\s*declaration\s+uses\s+[`'\"]sorry[`'\"]"
)
# Lean wraps long reports: the break can fall after the declaration name,
# inside `depends on axioms:`, or before the `[`.  Requiring the whole
# `'name' depends on axioms: [` on one line made a wrapped report invisible
# to the audit, unapproved axioms included.
AXIOM_REPORT_START = re.compile(
    r"(?m)^(?:[^\n]*:\d+:\d+:\s*(?:info:\s*)?|info:[ \t]*|[ \t]*)?"
    r"'(?:«[^»]*»|[^\n']|'(?!\s+depends\s+on\s+axioms\s*:))+'"
    r"\s+depends\s+on\s+axioms\s*:\s*\["
)
# A quoted name component can contain a comma or a closing bracket.
AXIOM_REPORT_SEPARATOR = re.compile(r"«[^»]*»|[,\]]")
# Anything report-shaped that is not a well-formed `... axioms: [` opening
# (missing colon or brackets, e.g. a truncated report) must fail closed
# instead of matching nothing and passing unaudited.
# The name alternatives mirror AXIOM_REPORT_START: without the prime
# alternative, a malformed report for a declaration whose name ends in
# a prime (`'foo'' depends on axioms [sorryAx]`) matched neither
# pattern and passed unaudited.
AXIOM_REPORT_LIKE = re.compile(
    r"'(?:«[^»]*»|[^\n']|'(?!\s+depends\s+on\s+axioms\s*:))+'"
    r"\s+depends\s+on\s+axioms(?!\s*:\s*\[)"
)
# Lean's empty report is `'name' does not depend on any axioms` with no
# list.  The same claim carrying a list (`... any axioms: [sorryAx]`)
# matched neither pattern above -- it has no `depends on axioms` -- so
# the listed axioms passed unaudited.  A no-axioms claim that goes on
# to list axioms is report-shaped and contradictory; fail closed.
AXIOM_NO_DEPEND_LIKE = re.compile(
    r"'(?:«[^»]*»|[^\n']|"
    r"'(?!\s+does\s+not\s+depend\s+on\s+(?:any\s+)?axioms\b))+'"
    r"\s+does\s+not\s+depend\s+on\s+(?:any\s+)?axioms\s*(?::|\[)"
)
AXIOM_NAME = re.compile(NAME)
STANDARD_AXIOMS = {"propext", "Classical.choice", "Quot.sound"}
ANSI_RE = re.compile(
    r"\x1b(?:\[[0-?]*[ -/]*[@-~]|\][^\x07\x1b]*(?:\x07|\x1b\\\\)|[@-Z\\-_])")


def main(argv: list[str] | None = None) -> int:
    args = sys.argv[1:] if argv is None else argv
    if args:
        # No arguments are defined; the audit reads stdin only. Refuse a
        # stray argument (e.g. a log filename) instead of silently
        # auditing whatever stdin holds -- empty stdin would pass while
        # the named output goes unchecked.
        print("Usage: python3 scripts/check-iteration-output.py < output.log",
              file=sys.stderr)
        return 2
    # Build output can carry non-UTF-8 bytes (a stray byte from compiler
    # output); decoding stdin strictly crashed the audit with a
    # UnicodeDecodeError traceback before it classified anything, so a
    # sorry warning or unapproved axiom later in the same output went
    # unreported. Decode leniently, like check-warning-log.py: the
    # replacement character cannot hide a sorry warning or an axiom
    # report (a corrupted axiom name simply fails as unapproved).
    buffer = getattr(sys.stdin, "buffer", None)
    output = (buffer.read().decode("utf-8", errors="replace")
              if buffer is not None else sys.stdin.read())
    output = ANSI_RE.sub("", output)
    residuals, manifest_errors = load_manifest(ALLOWLIST_PATH)
    if manifest_errors:
        print("\n".join(manifest_errors))
        return 2
    if AXIOM_REPORT_LIKE.search(output):
        print("A reported axiom list is malformed (expected "
              "'name' depends on axioms: [...]).")
        return 2
    if AXIOM_NO_DEPEND_LIKE.search(output):
        print("A reported axiom list is malformed (a 'does not depend "
              "on any axioms' report cannot list axioms).")
        return 2
    starts = list(AXIOM_REPORT_START.finditer(output))
    unapproved: set[str] = set()
    for index, start in enumerate(starts):
        limit = starts[index + 1].start() if index + 1 < len(starts) else len(output)
        entry_start = start.end()
        entries: list[str] = []
        for token in AXIOM_REPORT_SEPARATOR.finditer(output, entry_start, limit):
            if token[0].startswith("«"):
                continue
            name = output[entry_start:token.start()].strip()
            entries.append(name)
            if AXIOM_NAME.fullmatch(name):
                name = canonical_name(name)
            if name and name not in STANDARD_AXIOMS and (
                name == "sorryAx" or name not in residuals
            ):
                unapproved.add(name)
            if token[0] == "]":
                break
            entry_start = token.end()
        else:
            print("A reported axiom list never closes.")
            return 2
        # `[]` is a valid empty list; an empty entry anywhere else
        # (`[propext,,]`, `[, propext]`, `[propext, ]`) is a malformed
        # report whose dropped entry could be the unapproved axiom.
        if len(entries) > 1 and not all(entries):
            print("A reported axiom list has an empty entry.")
            return 2
    if unapproved:
        print("Unapproved axiom(s): " + ", ".join(sorted(unapproved)))
        return 2
    warnings = [match[0] for match in SORRY_WARNING.finditer(output)]
    if warnings:
        print("\n".join(warnings))
        return 1
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
