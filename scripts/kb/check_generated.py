#!/usr/bin/env python3
"""Check that committed knowledge-base generated files are fresh."""

from __future__ import annotations

import json
import subprocess
import sys
from pathlib import Path

from common import (
    DEFAULT_BIB_PATH,
    DEFAULT_CITATIONS_JSON,
    DEFAULT_DECLARATIONS_JSON,
    DEFAULT_DEDUP_REPORT,
    DEFAULT_LEAN_ROOTS,
    DEFAULT_REFERENCES_JSON,
    REPO_ROOT,
)
from extract_declarations import extract_declarations
from extract_lean_citations import extract_citations
from find_dedup_candidates import build_report
from sync_from_bib import build_payload


def _no_duplicate_keys(pairs: list[tuple[str, object]]) -> dict[str, object]:
    """Build a JSON object, rejecting duplicate keys instead of keeping the last."""
    result: dict[str, object] = {}
    for key, value in pairs:
        if key in result:
            raise ValueError(f"duplicate key {key!r}")
        result[key] = value
    return result


def load_json(path: Path) -> dict[str, object]:
    """Load a committed generated JSON file, rejecting duplicate keys."""
    return json.loads(path.read_text(encoding="utf-8"), object_pairs_hook=_no_duplicate_keys)


def compare_text(name: str, expected: str, actual_path: Path) -> list[str]:
    """Return a human-readable error if a generated text file is stale."""

    try:
        # Only a regular file is read: a FIFO squatting on the path
        # would block read_text forever waiting for a writer, instead
        # of reporting stale output like a missing file or directory.
        # A symlink is stale even when its target holds the expected
        # text: regenerate.py publishes by renaming a temp file onto
        # the path, replacing the link with a regular file, so a
        # symlinked generated file is not the committed output this
        # check certifies (the refresh path already refuses links).
        actual = actual_path.read_text(encoding="utf-8") \
            if actual_path.is_file() and not actual_path.is_symlink() else None
    except (OSError, UnicodeDecodeError):
        # Missing, or a directory squatting on the path: stale output
        # to regenerate, not a traceback.
        actual = None
    if actual == expected:
        return []
    return [
        f"{actual_path.relative_to(REPO_ROOT)} is out of date; regenerate it with "
        f"`uv run --no-project --python 3.12 python ./scripts/kb/{name}`."
    ]


def expected_citations(keys: list[str]) -> dict[str, object]:
    """Build the expected Lean citation payload."""

    payload = extract_citations(DEFAULT_LEAN_ROOTS, keys)
    payload["reference_source"] = DEFAULT_REFERENCES_JSON.relative_to(REPO_ROOT).as_posix()
    return payload


def compare_payload(name: str, expected: dict[str, object], actual_path: Path) -> list[str]:
    """Return a human-readable error if a generated file is stale."""

    try:
        # As in compare_text: never open a non-regular generated path,
        # whose read could block (FIFO) instead of reporting stale,
        # and a symlinked generated file is stale even when its
        # target holds the expected payload.
        actual = load_json(actual_path) \
            if actual_path.is_file() and not actual_path.is_symlink() else None
    except (OSError, ValueError, RecursionError):
        # Missing, a directory squatting on the path, or malformed
        # (including duplicate-key and deeply nested) generated JSON is
        # stale output to regenerate, not a traceback.
        actual = None
    if actual == expected and json.dumps(actual, sort_keys=True) == \
            json.dumps(expected, sort_keys=True):
        return []
    return [
        f"{actual_path.relative_to(REPO_ROOT)} is out of date; regenerate it with "
        f"`uv run --no-project --python 3.12 python ./scripts/kb/{name}`."
    ]


class RefreshRefused(RuntimeError):
    """A local catalog cannot be refreshed without touching another path."""


def refresh_untracked_catalog(path: Path, content: str) -> None:
    """Materialize a local catalog only when it is intentionally untracked."""

    tracked = subprocess.run(
        ["git", "ls-files", "--error-unmatch", "--", path.relative_to(REPO_ROOT).as_posix()],
        cwd=REPO_ROOT, capture_output=True, check=False,
    )
    if tracked.returncode == 0:
        return
    if tracked.returncode != 1:
        raise RuntimeError(tracked.stderr.decode())
    # An untracked catalog is local materialization only: never write
    # through a symlink, which would overwrite its target (possibly
    # outside the repository) instead of creating the catalog file.
    cursor = REPO_ROOT
    for part in path.relative_to(REPO_ROOT).parts:
        cursor = cursor / part
        if cursor.is_symlink():
            raise RefreshRefused(
                f"Refusing to refresh untracked catalog through symlink: {cursor}"
            )
    if path.is_file() and path.stat().st_nlink > 1:
        # A hard-linked catalog is the same inode as another file:
        # write_text would truncate that file, the same overwrite the
        # symlink refusal above exists to prevent.
        raise RefreshRefused(
            f"Refusing to refresh hard-linked untracked catalog: {path}"
        )
    if path.exists() and not path.is_file():
        raise RefreshRefused(f"Refusing to refresh non-regular catalog: {path}")
    try:
        path.parent.mkdir(parents=True, exist_ok=True)
        path.write_text(content, encoding="utf-8")
    except (FileExistsError, NotADirectoryError, IsADirectoryError) as error:
        raise RefreshRefused(
            f"Refusing to refresh untracked catalog {path}: {error}"
        ) from error


def main(argv: list[str] | None = None) -> int:
    """Entry point."""
    args = sys.argv[1:] if argv is None else argv
    if args:
        # No arguments are defined; refuse them instead of silently dropping
        # a mistyped flag (including --help) and running anyway -- running
        # refreshes untracked catalogs, so --help must not have side effects.
        print("Usage: python3 scripts/kb/check_generated.py", file=sys.stderr)
        return 2

    try:
        return _check()
    except (OSError, ValueError, RuntimeError) as error:
        print(f"Cannot check generated kb files: {error}", file=sys.stderr)
        return 2


def _check() -> int:
    expected_references = build_payload(DEFAULT_BIB_PATH)
    keys = sorted(expected_references["entries"])
    errors: list[str] = []
    errors.extend(compare_payload("sync_from_bib.py", expected_references, DEFAULT_REFERENCES_JSON))
    errors.extend(
        compare_payload(
            "extract_lean_citations.py",
            expected_citations(keys),
            DEFAULT_CITATIONS_JSON,
        )
    )
    expected_declarations = extract_declarations(DEFAULT_LEAN_ROOTS)
    # sort_keys like common.write_json, which regenerate.py writes this
    # same payload through; insertion order here made the two commands
    # rewrite each other's catalog with pure key-order churn.
    # A refused refresh (symlink/hard-link/directory squat) is stale
    # output to report alongside the comparisons below, not a
    # traceback that hides every other result.
    try:
        refresh_untracked_catalog(
            DEFAULT_DECLARATIONS_JSON,
            json.dumps(expected_declarations, indent=2, sort_keys=True) + "\n",
        )
    except RefreshRefused as error:
        errors.append(str(error))
    else:
        errors.extend(compare_payload(
            "extract_declarations.py", expected_declarations, DEFAULT_DECLARATIONS_JSON
        ))
    expected_report = build_report(expected_declarations) + "\n"
    try:
        refresh_untracked_catalog(DEFAULT_DEDUP_REPORT, expected_report)
    except RefreshRefused as error:
        errors.append(str(error))
    else:
        errors.extend(compare_text(
            "find_dedup_candidates.py", expected_report, DEFAULT_DEDUP_REPORT
        ))

    if errors:
        print("Knowledge base generated files are stale:")
        for error in errors:
            print(f"  - {error}")
        return 1

    print("Knowledge base generated files are up to date.")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
