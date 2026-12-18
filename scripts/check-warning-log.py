#!/usr/bin/env python3
"""Fail when a build log contains warnings that match a scoped warning budget."""

from __future__ import annotations

import argparse
import json
import os
import re
import stat
import sys
from pathlib import Path


class _SingleValueAction(argparse.Action):
    """Store one value, refusing a repeated scalar option.

    Plain ``store`` is last-wins, so ``--source-inventory reviewed.json
    --source-inventory other.json`` silently gated on the second inventory
    and dropped the first; a repeated ``--label`` likewise relabelled the
    budget. The repeatable options (``--path-prefix``,
    ``--exclude-substring``) keep ``append``; these scalar options name one
    inventory and one label, so a second spelling is ambiguous, not an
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
    parser = argparse.ArgumentParser(
        description="Check a build log for warnings under selected path prefixes.",
        allow_abbrev=False,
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
        action=_SingleValueAction,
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
        action=_SingleValueAction,
        default="matching warnings",
        help="Human-readable name for the warning class being checked.",
    )
    return parser.parse_args()


def _read_regular_text(path: Path, errors: str | None = None) -> str:
    """Read a regular file, refusing FIFOs/devices instead of blocking on them.

    ``Path.read_text`` on a FIFO with no writer blocks forever, so a gate
    pointed at one hangs until the CI timeout instead of failing cleanly,
    and a character device such as ``/dev/null`` reads as an empty log or
    inventory. Open non-blocking and check the opened descriptor itself
    (not the path, which could be swapped after a stat) so only a regular
    file is ever read; symlinks to regular files still work.
    """
    fd = os.open(path, os.O_RDONLY | getattr(os, "O_NONBLOCK", 0))
    try:
        if not stat.S_ISREG(os.fstat(fd).st_mode):
            raise OSError("not a regular file")
    except BaseException:
        os.close(fd)
        raise
    with os.fdopen(fd, encoding="utf-8", errors=errors) as handle:
        return handle.read()


def _without_dot_slash(path: str) -> str:
    """Remove redundant separators and dot segments without widening directory prefixes.

    A path that is only ``.`` (or ``./``) names no file or prefix at all:
    it normalises to the empty string, which callers refuse -- left as
    ``.`` it could never match a stripped warning path and the gate
    passed with real warnings in the log, while ``./`` became the empty
    prefix and matched everything.
    """
    # Drop empty and dot segments together. Stripping just "./" from
    # ".//ArkLib" first would incorrectly make a relative path absolute.
    # A ".." segment cancels the segment before it, lexically: a log path
    # spelled ArkLib/../ArkLib/Tests/Foo.lean is the ArkLib/Tests file,
    # and left unresolved it matched neither the prefix nor the inventory
    # and its warning escaped the budget. A leading ".." (one that would
    # climb out of the tree) is kept, so it still matches nothing here.
    path = path.replace("\\", "/")
    parts: list[str] = []
    for part in path.split("/"):
        if part in ("", "."):
            continue
        if part == ".." and parts and parts[-1] != "..":
            parts.pop()
        elif part == ".." and path.startswith("/"):
            continue
        else:
            parts.append(part)
    root = "/" if path.startswith("/") else ""
    if not parts:
        return root
    trailing = "/" if path.endswith(("/", "/.", "/..")) else ""
    return root + "/".join(parts) + trailing


def _object_without_duplicate_keys(pairs: list[tuple[str, object]]) -> dict:
    """Build a JSON object, refusing a repeated key instead of last-wins.

    ``json.loads`` silently keeps the last value, so an inventory spelled
    ``{"files": ["ArkLib/Foo.lean"], "files": ["ArkLib/Other.lean"]}``
    dropped the reviewed file and its warnings escaped the budget while
    the gate reported no matching warnings. A duplicate key (including an
    escaped spelling of the same key) makes the inventory ambiguous, so
    it is malformed like the other shapes refused below.
    """
    obj: dict = {}
    for key, value in pairs:
        if key in obj:
            raise ValueError(f"duplicate key {key!r} in source inventory")
        obj[key] = value
    return obj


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
        data = json.loads(
            _read_regular_text(path),
            object_pairs_hook=_object_without_duplicate_keys,
        )
    except (OSError, UnicodeDecodeError, ValueError, RecursionError) as error:
        # RecursionError too: a deeply nested inventory raises it from the
        # JSON decoder, not JSONDecodeError, and it must take the same
        # clean gate-error path instead of a traceback.
        # UnicodeDecodeError too: a stray non-UTF-8 byte raised it before
        # JSON parsing, crashing the gate with a traceback instead of
        # this clean error. ValueError covers JSONDecodeError and the
        # duplicate-key refusal above.
        print(f"ERROR: cannot read source inventory {path}: {error}", file=sys.stderr)
        return None
    files = data.get("files") if isinstance(data, dict) else None
    # An empty list or empty path would likewise match no warning and pass.
    if (
        not isinstance(files, list)
        or not files
        or not all(isinstance(f, str) and f for f in files)
    ):
        print(
            f"ERROR: source inventory {path} must be an object with a "
            f'non-empty "files" list of strings',
            file=sys.stderr,
        )
        return None
    # Inventory entries may carry the same ``./`` spelling the log path is
    # normalized from below; without stripping it here, a listed file such
    # as ``./ArkLib/Foo.lean`` could never match and its warnings would
    # silently escape the budget. An entry that is only ``./`` names no
    # file at all, so it is malformed like an empty entry.
    normalized = [_without_dot_slash(f) for f in files]
    if (
        not all(normalized)
        or any(f != f.strip() for f in files)
        or any(entry.endswith("/") for entry in normalized)
    ):
        print(
            f"ERROR: source inventory {path} must be an object with a "
            f'non-empty "files" list of strings',
            file=sys.stderr,
        )
        return None
    inventory = set(normalized)
    inventory.add("ArkLib.lean")
    return inventory


def _warning_path_in_inventory(rest: str, source_files: set[str]) -> bool:
    """Whether a ``warning: `` line's path is in the source inventory.

    The path is the text before the ``:line:col:`` suffix, but a file name
    may itself contain a colon, so splitting at the first colon truncates
    such a path and its warning silently escapes the budget. Any
    colon-delimited prefix that is exactly an inventoried file counts.
    """
    if rest in source_files:
        return True
    start = 0
    while (colon := rest.find(":", start)) != -1:
        if rest[:colon] in source_files:
            return True
        start = colon + 1
    return False


def main() -> int:
    args = parse_args()
    if any(not prefix for prefix in args.path_prefix) or any(
        not substr for substr in args.exclude_substring
    ):
        print("ERROR: --path-prefix and --exclude-substring must not be empty.", file=sys.stderr)
        return 2
    log_path = Path(args.log_file)
    # Build logs can carry non-UTF-8 bytes (e.g. a warning message with a stray
    # byte from compiler output); decode leniently so the gate reports the
    # warnings instead of crashing on the first bad byte.
    try:
        lines = _read_regular_text(log_path, errors="replace").splitlines()
    except OSError as error:
        # A missing log or a directory is a gate failure with a clean
        # error, like a malformed inventory, not a traceback.
        print(f"ERROR: cannot read build log {log_path}: {error}", file=sys.stderr)
        return 2

    # A ``--path-prefix ./ArkLib/`` spelling must match the same warnings
    # as ``ArkLib/``: the log path is stripped of ``./`` below, so an
    # unstripped prefix could never match and the gate would pass with
    # real warnings in the log.
    prefixes = tuple(_without_dot_slash(prefix) for prefix in args.path_prefix)
    if any(not prefix for prefix in prefixes):
        print("ERROR: --path-prefix must not be empty or '.' alone.",
              file=sys.stderr)
        return 2
    source_files = None
    if args.source_inventory:
        source_files = _load_source_inventory(args.source_inventory)
        if source_files is None:
            return 1
    offenders: list[str] = []
    ansi = re.compile(r"\x1b(?:\[[0-?]*[ -/]*[@-~]|\][^\x07\x1b]*(?:\x07|\x1b\\\\)|[@-Z\\-_])")

    for raw_line in lines:
        line = ansi.sub("", raw_line)
        if not line.startswith("warning: "):
            continue
        # Lean prints the path as invoked, so a log captured from the repo
        # root can carry `./ArkLib/...`; that spelling must match the same
        # prefixes/inventory as `ArkLib/...`, not slip past the budget.
        # Normalise only the path, up to its :line:col: suffix: a ".." in
        # the message after it ("see a/../b") is prose, and resolving it
        # would cancel the file segment and let the warning escape.
        rest = line[len("warning: "):]
        located = re.search(r":\d+:\d+:", rest)
        if located:
            path = _without_dot_slash(rest[:located.start()]) + rest[located.start():]
        else:
            path = _without_dot_slash(rest)
        if prefixes and not path.startswith(prefixes):
            continue
        if source_files is not None and not _warning_path_in_inventory(path, source_files):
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
