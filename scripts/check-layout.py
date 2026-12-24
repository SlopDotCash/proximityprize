#!/usr/bin/env python3
# Copyright (c) 2026 nubs
# SPDX-License-Identifier: MIT OR Apache-2.0
# Authors: nubs (with Codex assistance)
"""Reject tracked source files outside the documented repository layout."""
from pathlib import PurePosixPath, Path
import subprocess
import sys

ROOT = Path(__file__).resolve().parents[1]
DIRECTORIES = {".codex", ".github", "ArkLib", "docbuild", "docs", "external", "scripts", "website"}
FILES = {".gitattributes", ".gitignore", ".gitmodules", "AGENTS.md", "CLAUDE.md",
         "AUTHORS", "PROGRESS.md", "ArkLib.lean", "CONTRIBUTING.md", "LICENSE", "LICENSE-MIT",
         "README.md", "lake-manifest.json", "lakefile.toml", "lean-toolchain"}


def violations(paths: list[str]) -> list[str]:
    # A single-component tracked entry at an allowed root is that root
    # itself -- a submodule/gitlink or symlink named e.g. `website` --
    # which `git ls-files` lists without a trailing slash or children.
    # Judging it only against FILES reported the documented root as
    # outside the layout it defines.
    return sorted(path for path in paths if (
        PurePosixPath(path).parts[0] not in DIRECTORIES
        if len(PurePosixPath(path).parts) > 1
        else path not in FILES
        and not (len(PurePosixPath(path).parts) == 1
                 and PurePosixPath(path).parts[0] in DIRECTORIES)))


def tracked_paths(output: bytes) -> list[str]:
    # backslashreplace keeps non-UTF-8 names reportable instead of crashing;
    # ASCII roots stay classifiable.
    return [p for p in output.decode(errors="backslashreplace").split("\0") if p]


def main() -> int:
    try:
        output = subprocess.check_output(["git", "ls-files", "-z"], cwd=ROOT)
    except (OSError, subprocess.CalledProcessError) as error:
        print(f"Repository layout failed: cannot list tracked files: {error}",
              file=sys.stderr)
        return 1
    paths = tracked_paths(output)
    if not paths:
        # Zero tracked files means this is not the repository tree the
        # checker guards; passing would classify nothing at all.
        print("Repository layout failed: no tracked files found.",
              file=sys.stderr)
        return 1
    errors = violations(paths)
    if errors:
        print("Tracked files outside the repository layout:", file=sys.stderr)
        print("\n".join(errors), file=sys.stderr)
        return 1
    print("Repository layout passed: source, documentation, tools and websites have distinct roots.")
    return 0


if __name__ == "__main__":
    if len(sys.argv) > 1:
        # No arguments are defined; refuse them instead of silently dropping
        # a mistyped flag (including --help) and running the check anyway.
        print("Usage: python3 scripts/check-layout.py", file=sys.stderr)
        raise SystemExit(2)
    raise SystemExit(main())
