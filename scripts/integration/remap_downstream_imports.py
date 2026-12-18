#!/usr/bin/env python3
"""Route classic downstream callers through their consolidated extension APIs.

Canonical upstream modules are never rewritten. Re-running the migration is
idempotent; comments, string literals and non-import commands are preserved.
"""

from __future__ import annotations

import argparse
import json
from pathlib import Path
import subprocess

from extract_downstream_extensions import (  # noqa: F401  (re-exported for callers)
    current_extension_module,
    plain_module_name,
    remap_imports,
)


ROOT = Path(__file__).resolve().parents[2]


def load_json_no_duplicates(path: Path):
    """Parse a JSON object file, refusing duplicate keys.

    Plain `json.loads` keeps the last duplicate silently, so a duplicated
    module mapping in downstream-extensions.json (e.g. from a bad merge)
    would remap callers to whichever target happened to come last.
    """
    def reject_duplicates(pairs):
        result = {}
        for key, value in pairs:
            if key in result:
                raise SystemExit(f"Duplicate key {key!r} in {path}")
            result[key] = value
        return result

    try:
        return json.loads(path.read_text(), object_pairs_hook=reject_duplicates)
    except (OSError, ValueError, RecursionError) as error:
        raise SystemExit(f"Cannot read {path}: {error}") from None


def may_contain_mapped_import(text: str, mapping: dict[str, str]) -> bool:
    """Fast rejection filter only; remap_imports lexes candidates below.

    A raw import-line regex cannot be the filter: a comment line between
    ``import`` and the module name makes it capture the comment instead, so
    the file would be skipped even though the lexer sees the import. Quoted
    components (`«ArkLib».Old`) name the same module as the plain spelling,
    so guillemets are dropped before the substring test; that only widens the
    candidate set, and `remap_imports` decides what actually denotes a module.
    """
    unquoted = text.replace("«", "").replace("»", "")
    return any(token in unquoted for token in mapping)


def strip_comment_suffix(token: str) -> str:
    """Module token with a comment glued to it removed.

    Lean allows a comment to start immediately after a module name
    (`import ArkLib.Old--note`), so a whitespace-split import token can carry
    a glued comment that keeps it out of the mapping. `remap_imports` handles
    the spelling (comments are masked first), and the substring filter in
    `may_contain_mapped_import` still sees the module, so `--check` agrees;
    this helper is kept for callers that tokenize import lines themselves.
    """
    for marker in ("--", "/-"):
        cut = token.find(marker)
        if cut >= 0:
            token = token[:cut]
    return token



class _SingleFlagAction(argparse.Action):
    """Set a flag once, refusing a repeated spelling."""

    def __init__(self, option_strings, dest, default=False, required=False, help=None):
        super().__init__(option_strings=option_strings, dest=dest, nargs=0,
                         const=True, default=default, required=required, help=help)

    def __call__(self, parser, namespace, values, option_string=None):
        seen = getattr(namespace, "_seen_single_options", None)
        if seen is None:
            seen = set()
            namespace._seen_single_options = seen
        if self.dest in seen:
            parser.error(f"argument {option_string}: may only be given once")
        seen.add(self.dest)
        setattr(namespace, self.dest, True)


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__, allow_abbrev=False)
    parser.add_argument("--check", action=_SingleFlagAction, help="Report candidates from the historical map without writing")
    args = parser.parse_args()
    historical = load_json_no_duplicates(ROOT / "scripts/integration/downstream-extensions.json")
    # Validate the shapes before trusting them: a "files" string passed to
    # set() became its characters, so no canonical path matched and the
    # migration rewrote canonical modules it promises never to touch; a
    # missing key or non-string mapping value tracebacked instead.
    def module_name(value: object) -> bool:
        return isinstance(value, str) and all(
            part.replace("'", "_").isidentifier() for part in value.split("."))

    # An empty mapping is as malformed as an empty canonical inventory
    # (refused below): every downstream caller would be skipped by the
    # substring filter, so --check passed and migration no-opped silently
    # on a truncated downstream-extensions.json.
    if not isinstance(historical, dict) or not historical or not all(
            module_name(source) and module_name(target)
            for source, target in historical.items()):
        raise SystemExit(
            "downstream-extensions.json must map module names to module names")
    upstream = load_json_no_duplicates(ROOT / "scripts/arklib-upstream.json")
    files = upstream.get("files") if isinstance(upstream, dict) else None
    if not isinstance(files, list) or not files or not all(
            isinstance(name, str) and name for name in files):
        raise SystemExit(
            'arklib-upstream.json must be an object with a "files" list of paths')
    # The extraction receipt describes its original integration commit. Adapt
    # destinations when reading it instead of rewriting historical provenance.
    mapping = {source: current_extension_module(target)
               for source, target in historical.items()}
    canonical = set(files)
    paths = subprocess.check_output(
        ["git", "ls-files", "-z", "--", "ArkLib/*.lean"], cwd=ROOT
    ).decode().split("\0")
    # Match the exact spelling Git supplies. An alias such as "./ArkLib/Foo.lean"
    # otherwise passes the shape check but fails to protect ArkLib/Foo.lean.
    unknown = canonical.difference(paths)
    if unknown:
        raise SystemExit(f"Untracked canonical paths in arklib-upstream.json: {sorted(unknown)}")
    changed = []
    for relative in paths:
        if not relative or relative in canonical:
            continue
        path = ROOT / relative
        if not path.is_file():
            raise SystemExit(f"Missing tracked downstream source: {relative}")
        original = path.read_text()
        # This is only a fast rejection filter: a mapped module must appear
        # somewhere, possibly with quoted components or on a continuation line
        # of the import list. A candidate is still lexed below, so import-like
        # text in comments or literals cannot change source.
        if not may_contain_mapped_import(original, mapping):
            continue
        # An extension imports its canonical counterpart for the shared API.
        # Redirecting that edge to the extension itself creates a cycle.
        module = relative.removesuffix(".lean").replace("/", ".")
        allowed = {src: dst for src, dst in mapping.items() if dst != module}
        rewritten = remap_imports(original, allowed)
        if rewritten != original:
            # A downstream path that is a symlink or hard link writes
            # through to its target, which may be a canonical module this
            # migration promises never to rewrite. Refuse it (in --check
            # mode nothing is written, so reporting it is still correct),
            # and defer every write until the whole scan has passed so a
            # refusal does not leave a half-migrated tree.
            if not args.check and (path.is_symlink() or path.stat().st_nlink > 1):
                raise SystemExit(
                    f"Refusing to migrate linked downstream source: {relative}")
            changed.append((relative, path, rewritten))
    if args.check:
        for relative, _, _ in changed:
            print(relative)
        if changed:
            print(f"{len(changed)} downstream callers match the historical import map. Review their API usage.")
            return 1
    else:
        for _, path, rewritten in changed:
            path.write_text(rewritten)
        print(f"Migrated imports in {len(changed)} downstream source files.")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
