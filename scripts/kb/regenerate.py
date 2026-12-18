#!/usr/bin/env python3
"""Regenerate ArkLib knowledge-base derived files."""

from __future__ import annotations

import argparse
from collections.abc import Callable
import os
from pathlib import Path
import shutil
import tempfile

from common import (
    DEFAULT_BIB_PATH,
    DEFAULT_CITATIONS_JSON,
    DEFAULT_DECLARATIONS_JSON,
    DEFAULT_DEDUP_REPORT,
    DEFAULT_LEAN_ROOTS,
    DEFAULT_REFERENCES_JSON,
    REPO_ROOT,
    write_json,
)
from extract_declarations import extract_declarations
from extract_lean_citations import extract_citations
from find_dedup_candidates import build_report
# Missing-paper/metadata scaffolding is delegated to the shared helper so that the
# input and overwrite guards live in one place (`scaffold_paper.write_if_allowed`);
# its default is non-overwriting, matching the previous inline loop here.
from scaffold_paper import scaffold_missing
from sync_from_bib import build_payload



class _SingleFlagAction(argparse.Action):
    """Store True once, refusing a repeated flag."""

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


def parse_args() -> argparse.Namespace:
    """Parse CLI arguments."""

    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument(
        "--no-paper-stubs",
        action=_SingleFlagAction,
        help="Only refresh generated indexes; do not scaffold missing cited paper pages.",
    )
    return parser.parse_args()


def _publish_generated(outputs: list[tuple[Path, Callable[[Path], None]]]) -> None:
    """Publish a generated set without leaving it half-refreshed.

    Every target directory is created first, then each payload is written
    to a temp file in its target directory; the temps are renamed into
    place only once all of them have been written successfully. If any
    temp write fails, the temps are removed and the previous set stays
    untouched. Current targets are backed up before the first rename,
    so a rename failing partway rolls the already-renamed files back
    instead of leaving a half-refreshed set.
    """

    for target, _write in outputs:
        target.parent.mkdir(parents=True, exist_ok=True)
    temps: list[tuple[Path, Path]] = []
    backups: list[tuple[Path, Path | None]] = []
    try:
        for target, write in outputs:
            fd, name = tempfile.mkstemp(
                dir=target.parent, prefix=f".{target.name}.", suffix=".tmp"
            )
            os.close(fd)
            temp = Path(name)
            temps.append((temp, target))
            write(temp)
            mode = target.stat().st_mode & 0o777 if target.exists() else 0o644
            temp.chmod(mode)
        # Back up every current target before renaming any of them: the
        # renames themselves can still fail partway (e.g. a target path
        # is now a directory, or permissions changed), and without a
        # backup the set would be left half-refreshed -- new references
        # beside stale citations -- with the temp files left behind.
        for _temp, target in temps:
            if target.is_file() or target.is_symlink():
                fd, name = tempfile.mkstemp(
                    dir=target.parent, prefix=f".{target.name}.", suffix=".bak"
                )
                os.close(fd)
                backup = Path(name)
                backups.append((target, backup))
                if target.is_symlink():
                    # Back up the link itself, not its contents: copying
                    # through it rolled a symlinked target back as a
                    # regular file (the link was lost), and copy2 on a
                    # dangling link raised before anything published.
                    backup.unlink()
                    backup.symlink_to(os.readlink(target))
                else:
                    shutil.copy2(target, backup)
            else:
                backups.append((target, None))
    except BaseException:
        for temp, _target in temps:
            temp.unlink(missing_ok=True)
        for _target, backup in backups:
            if backup is not None:
                backup.unlink(missing_ok=True)
        raise
    published: list[tuple[Path, Path | None]] = []
    try:
        for (temp, target), (_target, backup) in zip(temps, backups):
            os.replace(temp, target)
            published.append((target, backup))
    except BaseException:
        for target, backup in reversed(published):
            if backup is not None:
                os.replace(backup, target)
            else:
                target.unlink(missing_ok=True)
        for temp, _target in temps:
            temp.unlink(missing_ok=True)
        for _target, backup in backups:
            if backup is not None:
                backup.unlink(missing_ok=True)
        raise
    for _target, backup in backups:
        if backup is not None:
            backup.unlink(missing_ok=True)


def main() -> int:
    """Entry point."""

    args = parse_args()

    # Compute every generated payload before writing any of them: if an
    # extractor or the report builder fails, the previously generated set
    # stays intact instead of being left half-refreshed (new references
    # beside stale citations/declarations).
    try:
        references = build_payload(DEFAULT_BIB_PATH)

        keys = sorted(references["entries"])
        citations = extract_citations(DEFAULT_LEAN_ROOTS, keys)
        citations["reference_source"] = DEFAULT_REFERENCES_JSON.relative_to(REPO_ROOT).as_posix()

        declarations = extract_declarations(DEFAULT_LEAN_ROOTS)
        dedup_report = build_report(declarations) + "\n"

        _publish_generated(
            [
                (DEFAULT_REFERENCES_JSON, lambda path: write_json(path, references)),
                (DEFAULT_CITATIONS_JSON, lambda path: write_json(path, citations)),
                (DEFAULT_DECLARATIONS_JSON, lambda path: write_json(path, declarations)),
                (
                    DEFAULT_DEDUP_REPORT,
                    lambda path: path.write_text(dedup_report, encoding="utf-8"),
                ),
            ]
        )
    except (OSError, ValueError) as error:
        # Named builder/publish failures (duplicate BibTeX keys,
        # directory squatting on a generated file after rollback)
        # are one-line refusals, not tracebacks.
        raise SystemExit(str(error)) from error

    print(f"Regenerated {DEFAULT_REFERENCES_JSON.relative_to(REPO_ROOT)}")
    print(f"Regenerated {DEFAULT_CITATIONS_JSON.relative_to(REPO_ROOT)}")
    print(f"Regenerated {DEFAULT_DECLARATIONS_JSON.relative_to(REPO_ROOT)}")
    print(f"Regenerated {DEFAULT_DEDUP_REPORT.relative_to(REPO_ROOT)}")

    if not args.no_paper_stubs:
        cited_keys = sorted(citations["keys"])
        written = scaffold_missing(cited_keys, references["entries"])
        if written:
            for path in written:
                print(f"Scaffolded {path.relative_to(REPO_ROOT)}")
        else:
            print("No missing cited paper pages or source metadata to scaffold.")

    return 0


if __name__ == "__main__":
    raise SystemExit(main())

