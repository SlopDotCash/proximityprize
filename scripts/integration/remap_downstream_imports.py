#!/usr/bin/env python3
"""Route classic downstream callers through their consolidated extension APIs.

Canonical upstream modules are never rewritten. Re-running the migration is
idempotent; comments, string literals and non-import commands are preserved.
"""

from __future__ import annotations

import argparse
import json
from pathlib import Path
import re
import subprocess

from extract_downstream_extensions import NAME, current_extension_module, lexical_mask


ROOT = Path(__file__).resolve().parents[2]
RAW_IMPORT = re.compile(r"(?m)^[ \t]*(?:(?:public|meta)\s+)*import\s+(?:all\s+)?([^\n]+)")
_COMPONENT = re.compile(r"«([^»\n]+)»|([^.«»]+)")


def plain_module_name(token: str) -> str:
    """The module a name token denotes, with dot-free «…» components unquoted.

    Lean treats a dot-free quoted component as that component's plain name, so
    `«ArkLib».Old` and `ArkLib.«Old»` are both the module `ArkLib.Old`. A quoted
    component containing a dot or whitespace is one atomic name instead, so
    `«ArkLib.Old»` is returned unchanged and never matches a plain mapping key.
    """
    parts = []
    for match in _COMPONENT.finditer(token):
        quoted, plain = match.groups()
        if quoted is not None and ("." in quoted or any(ch.isspace() for ch in quoted)):
            return token
        parts.append(quoted if quoted is not None else plain)
    return ".".join(parts)


def remap_imports(text: str, mapping: dict[str, str]) -> str:
    """Rewrite mapped import modules, however their components are spelled.

    Comments and literals are masked before locating imports, so import-like
    text inside them is preserved; indented import commands are rewritten too.
    """
    masked, _ = lexical_mask(text)
    replacements = []
    for match in RAW_IMPORT.finditer(masked):
        for token in re.finditer(NAME, match.group(1)):
            old = plain_module_name(token.group(0))
            if old in mapping:
                start = match.start(1) + token.start()
                replacements.append((start, start + len(token.group(0)), mapping[old]))
    for start, end, replacement in reversed(replacements):
        text = text[:start] + replacement + text[end:]
    return text


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--check", action="store_true", help="Report stale callers without writing")
    args = parser.parse_args()
    historical = json.loads((ROOT / "scripts/integration/downstream-extensions.json").read_text())
    # The extraction receipt describes its original integration commit. Adapt
    # destinations when reading it instead of rewriting historical provenance.
    mapping = {source: current_extension_module(target)
               for source, target in historical.items()}
    canonical = set(json.loads((ROOT / "scripts/arklib-upstream.json").read_text())["files"])
    paths = subprocess.check_output(
        ["git", "ls-files", "-z", "--", "ArkLib/*.lean"], cwd=ROOT
    ).decode().split("\0")
    changed = []
    for relative in paths:
        if not relative or relative in canonical:
            continue
        path = ROOT / relative
        if not path.is_file():
            raise SystemExit(f"Missing tracked downstream source: {relative}")
        original = path.read_text()
        # This is only a fast rejection filter. A candidate is still lexed below,
        # so import-like text in comments or literals cannot change source.
        if not any(plain_module_name(token) in mapping
                   for match in RAW_IMPORT.finditer(original)
                   for token in match[1].split()):
            continue
        rewritten = remap_imports(original, mapping)
        if rewritten != original:
            changed.append(relative)
            if not args.check:
                path.write_text(rewritten)
    if args.check:
        for path in changed:
            print(path)
        if changed:
            print(f"{len(changed)} downstream callers need import migration.")
            return 1
    else:
        print(f"Migrated imports in {len(changed)} downstream source files.")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
