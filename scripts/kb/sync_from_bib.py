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
    if not entries:
        raise ValueError(
            f"{bib_path} contains no bibliography entries; "
            "refusing to write an empty bibliography export")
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
    """Store one value, refusing a repeated scalar option.

    Plain ``store`` is last-wins, so a repeated scalar option silently
    re-aims the run at the second value and drops the first. Each such
    option names one value, so a second spelling is ambiguous, not an
    override.
    """

    def __call__(self, parser, namespace, values, option_string=None):
        seen = getattr(namespace, "_seen_single_options", None)
        if seen is None:
            seen = set()
            namespace._seen_single_options = seen
        if self.dest in seen:
            parser.error(f"argument {option_string}: may only be given once")
        seen.add(self.dest)
        setattr(namespace, self.dest, values)


def parse_args() -> argparse.Namespace:
    """Parse CLI arguments."""

    # allow_abbrev=False: --b/--o must not be silently accepted as
    # --bib/--output, or a truncated flag quietly reads or writes a
    # different file than the caller spelled.
    parser = argparse.ArgumentParser(description=__doc__, allow_abbrev=False)
    parser.add_argument(
        "--bib",
        action=_SingleValueAction,
        type=Path,
        default=DEFAULT_BIB_PATH,
        help="Path to references.bib",
    )
    parser.add_argument(
        "--output",
        action=_SingleValueAction,
        type=Path,
        default=DEFAULT_REFERENCES_JSON,
        help="Output path for the generated references.json",
    )
    return parser.parse_args()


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
    if output_path.suffix.casefold() in {".lean", ".bib"}:
        # A Lean source is a plain, unlinked, regular file, so it passes
        # the checks above and write_json would replace it with the
        # bibliography export. The sibling report writers (sorry_census,
        # extract_declarations) already refuse a .lean output.
        raise SystemExit(
            f"Refusing to write bibliography export over a Lean or BibTeX source: {args.output}")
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
