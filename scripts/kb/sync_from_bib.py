#!/usr/bin/env python3
"""Generate the normalized bibliography export for the ArkLib knowledge base."""

from __future__ import annotations

import argparse
from pathlib import Path

from common import DEFAULT_BIB_PATH, DEFAULT_REFERENCES_JSON, REPO_ROOT, load_bib_entries, write_json


def source_bib_label(bib_path: Path) -> str:
    """Repo-relative label when possible; a --bib copy outside the repo
    (or a relative path) keeps its own spelling instead of crashing."""

    try:
        return bib_path.relative_to(REPO_ROOT).as_posix()
    except ValueError:
        return bib_path.as_posix()


def build_payload(bib_path: Path) -> dict[str, object]:
    """Build the JSON payload written to ``references.json``."""

    entries = sorted(load_bib_entries(bib_path), key=lambda entry: entry.key)
    seen: set[str] = set()
    duplicates: list[str] = []
    for entry in entries:
        if entry.key in seen and entry.key not in duplicates:
            duplicates.append(entry.key)
        seen.add(entry.key)
    if duplicates:
        raise ValueError(f"Duplicate BibTeX key(s): {', '.join(duplicates)}")
    entries_json = {entry.key: entry.to_json() for entry in entries}
    return {
        "count": len(entries),
        "entries": entries_json,
        "source_bib": source_bib_label(bib_path),
    }


class _SingleValueAction(argparse.Action):
    """Store one value, refusing a repeated option.

    Plain argparse keeps the last ``--bib``/``--output`` silently, so a
    command line naming two bibliographies (or two export paths) exports
    from whichever came last with no sign the first was dropped.
    """

    def __call__(self, parser, namespace, values, option_string=None):
        if getattr(namespace, self.dest, None) is not None:
            parser.error(
                f"argument {option_string}: may only be given once")
        setattr(namespace, self.dest, values)


def parse_args() -> argparse.Namespace:
    """Parse CLI arguments."""

    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument(
        "--bib",
        type=Path,
        action=_SingleValueAction,
        default=None,
        help="Path to references.bib",
    )
    parser.add_argument(
        "--output",
        type=Path,
        action=_SingleValueAction,
        default=None,
        help="Output path for the generated references.json",
    )
    args = parser.parse_args()
    if args.bib is None:
        args.bib = DEFAULT_BIB_PATH
    if args.output is None:
        args.output = DEFAULT_REFERENCES_JSON
    return args


def main() -> int:
    """Entry point."""

    args = parse_args()
    try:
        bib_path = args.bib.resolve()
        output_path = args.output.resolve()
    except (OSError, RuntimeError) as error:
        raise SystemExit(f"Cannot resolve bibliography paths: {error}") from error
    if output_path == bib_path or (
        bib_path.is_file() and output_path.is_file()
        and bib_path.samefile(output_path)
    ):
        # Writing the JSON export over the source bibliography would
        # destroy the only copy of the .bib it was generated from. A
        # hard link to it resolves to a different path but is the same
        # inode, so the resolved-path comparison alone let it through.
        raise SystemExit(
            f"Refusing to overwrite the source bibliography: {bib_path}")
    if output_path.exists() and not output_path.is_file():
        raise SystemExit(
            f"Refusing non-regular bibliography export output: {output_path}")
    if args.output.is_symlink() or (
        output_path.is_file() and output_path.stat().st_nlink > 1
    ):
        raise SystemExit(f"Refusing linked bibliography export output: {args.output}")
    if output_path.suffix.casefold() == ".lean":
        # A Lean source is a plain, unlinked, regular file, so it passes
        # the checks above and write_json would replace it with the
        # bibliography export. The sibling report writers (sorry_census,
        # extract_declarations) already refuse a .lean output.
        raise SystemExit(
            f"Refusing to write bibliography export over a Lean source: {args.output}")
    try:
        payload = build_payload(bib_path)
    except (OSError, ValueError) as error:
        raise SystemExit(
            f"Cannot read bibliography {bib_path}: {error}") from error
    try:
        write_json(output_path, payload)
    except OSError as error:
        raise SystemExit(
            f"Cannot write bibliography export to {output_path}: {error}"
        ) from error
    print(f"Wrote {payload['count']} bibliography entries to {args.output}")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
