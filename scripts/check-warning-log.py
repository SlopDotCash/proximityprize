#!/usr/bin/env python3
"""Fail when a build log contains warnings that match a scoped warning budget."""

from __future__ import annotations

import argparse
import json
import sys
from pathlib import Path


def parse_args() -> argparse.Namespace:
    parser = argparse.ArgumentParser(
        description="Check a build log for warnings under selected path prefixes."
    )
    parser.add_argument("log_file", help="Path to the captured build log.")
    parser.add_argument(
        "--path-prefix",
        action="append",
        default=[],
        help="Only match warnings whose path starts with this prefix. Repeatable.",
    )
    parser.add_argument(
        "--source-inventory",
        type=Path,
        help="Only match the files in a reviewed upstream inventory (plus ArkLib.lean).",
    )
    parser.add_argument(
        "--exclude-substring",
        action="append",
        default=[],
        help="Ignore matching warnings that contain this substring. Repeatable.",
    )
    parser.add_argument(
        "--label",
        default="matching warnings",
        help="Human-readable name for the warning class being checked.",
    )
    return parser.parse_args()


def _load_source_inventory(path: Path) -> set[str] | None:
    """Read the reviewed upstream inventory, or None after a clean gate error.

    A malformed inventory must fail the gate, never pass it: the file used to
    be parsed inline, so a ``"files"`` value that is not a list of strings
    was passed straight to ``set()`` — a string silently became its
    characters, no warning path could match, and the gate reported "No
    matching warnings found" with real warnings in the log. A missing file,
    malformed JSON, or missing ``"files"`` key crashed with a bare traceback
    instead of an actionable error.
    """
    try:
        data = json.loads(path.read_text(encoding="utf-8"))
    except (OSError, json.JSONDecodeError) as error:
        print(f"ERROR: cannot read source inventory {path}: {error}", file=sys.stderr)
        return None
    files = data.get("files") if isinstance(data, dict) else None
    if not isinstance(files, list) or not all(isinstance(f, str) for f in files):
        print(
            f"ERROR: source inventory {path} must be an object with a "
            f'"files" list of strings',
            file=sys.stderr,
        )
        return None
    inventory = set(files)
    inventory.add("ArkLib.lean")
    return inventory


def main() -> int:
    args = parse_args()
    log_path = Path(args.log_file)
    lines = log_path.read_text(encoding="utf-8").splitlines()

    prefixes = tuple(f"warning: {prefix}" for prefix in args.path_prefix)
    source_files = None
    if args.source_inventory:
        source_files = _load_source_inventory(args.source_inventory)
        if source_files is None:
            return 1
    offenders: list[str] = []

    for line in lines:
        if not line.startswith("warning: "):
            continue
        if prefixes and not line.startswith(prefixes):
            continue
        if source_files is not None and line[len("warning: "):].split(":", 1)[0] not in source_files:
            continue
        if any(substr in line for substr in args.exclude_substring):
            continue
        offenders.append(line)

    if not offenders:
        print(f"No {args.label} found.")
        return 0

    print(f"ERROR: Found {len(offenders)} {args.label}:", file=sys.stderr)
    for line in offenders:
        print(line, file=sys.stderr)
    return 1


if __name__ == "__main__":
    raise SystemExit(main())
