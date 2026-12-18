#!/usr/bin/env python3
"""Per-module compile times that travel with the cached ArkLib build.

CI restores `.lake/build` from the latest `main` build and rebuilds only the modules whose inputs
changed. Lake prints a `Built <module> (<time>)` line exactly for those modules, so a build log is
a timing sample of the changed cone. `update` overlays such samples onto the table stored at
`.lake/build/arklib-module-times.json` and drops modules whose source file is gone.

Because Lake rebuilds a module whenever its source or any import changes, every entry was measured
against the inputs the module still has. The table is therefore a per-module profile of the whole
library at the cached commit, assembled from the runs that last rebuilt each module; its sum
estimates the compile time of a clean build without running one.
"""

from __future__ import annotations

import argparse
import json
import math
import pathlib
import re
from typing import Any

SCHEMA_VERSION = 1
MODULE_PREFIXES = ("ArkLib", "ArkLibTest")
# The report embeds the cached GitHub commit ID in a Markdown link.
# Accept only the full hexadecimal spelling written by CI.
COMMIT_PATTERN = re.compile(r"[0-9a-f]{40}")

# Lake's own formatter (`Lake/Build/Run.lean`) prints `NNNms` below 1s, one decimal between 1s
# and 10s, and whole seconds above 10s. Keep the precision Lake reported.
# Anchored to Lake's caption position: searching anywhere in the line let
# a warning quoting `Built ArkLib.Foo (999s)` record (and, later in the
# log, overwrite) a sample for a build that never happened. Lake prints
# the caption at line start, optionally after its status symbol and the
# `[n/m]` progress marker.
# ASCII digits and blanks only: ``\d`` and ``\s`` also match other
# Unicode decimal digits and spaces, and ``float`` parses e.g. the
# Arabic-Indic ``١٢`` as 12, so a quoted caption spelled with those
# recorded a sample Lake never printed (it writes plain ASCII).
TARGET_PATTERN = re.compile(
    r"^[ \t]*(?:[✔⚠✖ℹ][ \t]*)?(?:\[[0-9]+/[0-9]+\][ \t]*)?"
    r"Built[ \t]+(.+?)[ \t]+\(([0-9]+(?:\.[0-9]+)?)(ms|s)\)"
)


def parse_duration(value: str, unit: str) -> tuple[float, int]:
    """Return the duration in seconds together with the decimal places Lake actually reported."""
    if unit == "ms":
        return float(value) / 1000.0, 3 + len(value.partition(".")[2])
    return float(value), len(value.partition(".")[2])


def _components(module: str) -> list[str]:
    """Split a module name on dots outside «quoted» components.

    Lake prints a component that is not a plain identifier quoted, e.g.
    ``ArkLib.«Foo-Bar»`` for ``ArkLib/Foo-Bar.lean``; a dot or colon inside
    the quotes is part of that component, not a separator or a facet.
    """
    parts, current, quoted = [], [], False
    for char in module:
        if char == "«":
            quoted = True
        elif char == "»":
            quoted = False
        if char == "." and not quoted:
            parts.append("".join(current))
            current = []
        else:
            current.append(char)
    parts.append("".join(current))
    return parts


def canonical_module(module: str) -> str:
    """One spelling per module, however its components were quoted.

    A guillemet-quoted component with no dot or space is that component's
    plain name (`«ArkLib».Foo` and `ArkLib.«Foo»` both name the module in
    `ArkLib/Foo.lean`), matching `canonical_module_name` in the dependency
    graph generator; a component containing a dot or space keeps its
    quotes (`ArkLib.«Foo.Bar»` is `ArkLib/Foo.Bar.lean`, not the nested
    `ArkLib.Foo.Bar`), and so does one containing a colon or a
    guillemet: stripping `ArkLib.«Foo:bar»` (the module in
    `ArkLib/Foo:bar.lean`) yields `ArkLib.Foo:bar`, which `is_module`
    reads as a facet caption and drops, and stripping
    `ArkLib.«Foo«Bar»` leaves a bare `«` that `is_module` likewise
    rejects -- although both quoted spellings pass `is_module` as
    printed. Without this, the escaped-root caption failed the
    prefix check in `is_module` and was dropped, while `ArkLib.«Foo»`
    beside `ArkLib.Foo` kept two table entries for one source file and
    double-counted its compile time in the total.
    """
    parts = []
    for part in _components(module):
        if len(part) > 1 and part.startswith("«") and part.endswith("»"):
            inner = part[1:-1]
            if inner and "." not in inner and not any(
                    char.isspace() or char in ":«»" for char in inner):
                part = inner
        parts.append(part)
    return ".".join(parts)


def is_module(target: str) -> bool:
    # Facet-qualified captions (`Mod:c.o`, `Mod:dynlib`) are native work, not elaboration.
    quoted = False
    for char in target:
        if char == "«":
            quoted = True
        elif char == "»":
            quoted = False
        elif char == ":" and not quoted:
            return False
    if not any(target == prefix or target.startswith(prefix + ".")
               for prefix in MODULE_PREFIXES):
        return False
    # A caption Lake cannot have printed must not alias a real source:
    # ``ArkLib..Foo`` joins to ``ArkLib//Foo.lean`` and
    # ``ArkLib.«..».Foo`` to ``ArkLib/../Foo.lean``, so both survived the
    # source-exists filter in ``update_table`` as samples for a module
    # that was never built; a quoted ``«a/b»`` likewise names the source
    # of ``ArkLib.a.b``. Every component must be one plain or quoted
    # name, never empty, a dot segment, or a path.
    for part in _components(target):
        if len(part) > 1 and part.startswith("«") and part.endswith("»"):
            part = part[1:-1]
            if "»" in part:
                return False
        elif "«" in part or "»" in part or any(c.isspace() for c in part):
            return False
        if not part or part in (".", "..") or any(c in part for c in "/\\\0"):
            return False
    return True


def source_path(module: str) -> str:
    return "/".join(
        part[1:-1] if len(part) > 1 and part.startswith("«") and part.endswith("»") else part
        for part in _components(module)
    ) + ".lean"


def parse_logs(paths: list[pathlib.Path]) -> dict[str, dict[str, Any]]:
    """Return `{module: {"seconds", "decimals"}}` for every module built in the given logs."""
    built: dict[str, dict[str, Any]] = {}
    for path in paths:
        if not path.exists():
            continue
        for line in path.read_text(encoding="utf-8", errors="replace").splitlines():
            line = re.sub(r"\x1b\[[0-9;]*[A-Za-z]", "", line)
            match = TARGET_PATTERN.search(line)
            if not match:
                continue
            target = canonical_module(match.group(1).strip())
            if not is_module(target):
                continue
            # Later logs are later rebuilds (CI passes the library log
            # before the test log), so the newest sample for a module
            # overlays the older one instead of being dropped.
            seconds, decimals = parse_duration(match.group(2), match.group(3))
            # Lake reports whole milliseconds at finest: a duration that
            # parses to inf (a several-hundred-digit seconds field) or
            # carries more than 3 decimals is not a measurement, and
            # recording it poisoned the cached table -- its own loader
            # then rejected the whole baseline as corrupt.
            if not math.isfinite(seconds) or decimals > 3:
                continue
            built[target] = {"seconds": seconds, "decimals": decimals}
    return built


def empty_table() -> dict[str, Any]:
    return {"schema_version": SCHEMA_VERSION, "commit": None, "modules": {}}


def _valid_entry(entry: Any) -> bool:
    """Whether one cached entry has the shape `parse_logs` writes.

    Lake reports whole milliseconds at finest, so `decimals` is 0..3; anything
    else is a corrupt cache, not a measurement the report can format.
    """
    if not isinstance(entry, dict):
        return False
    seconds = entry.get("seconds")
    decimals = entry.get("decimals")
    if not isinstance(seconds, (int, float)) or isinstance(seconds, bool):
        return False
    try:
        # A huge-integer `seconds` parses as an int too large for float.
        finite = math.isfinite(seconds)
    except OverflowError:
        return False
    return (
        finite
        and seconds >= 0
        and isinstance(decimals, int)
        and not isinstance(decimals, bool)
        and 0 <= decimals <= 3
    )


def _no_duplicate_keys(pairs: list[tuple[str, Any]]) -> dict[str, Any]:
    result: dict[str, Any] = {}
    for key, value in pairs:
        if key in result:
            raise ValueError(f"duplicate key {key!r}")
        result[key] = value
    return result


def load_table(path: pathlib.Path) -> dict[str, Any] | None:
    """Load a table, or return None when it is absent or unreadable (treated as no baseline).

    The table travels with the CI build cache, so a truncated or corrupt copy
    must start afresh rather than fail the build: every entry is validated,
    not just the envelope, before callers sum or format the seconds.
    """
    try:
        table = json.loads(path.read_text(encoding="utf-8"),
                           object_pairs_hook=_no_duplicate_keys)
    except (OSError, ValueError, RecursionError):
        # ValueError covers JSONDecodeError and UnicodeDecodeError (invalid
        # UTF-8 in the cache); deeply nested JSON raises RecursionError.
        return None
    if not isinstance(table, dict) or type(table.get("schema_version")) is not int \
            or table.get("schema_version") != SCHEMA_VERSION:
        return None
    commit = table.get("commit")
    if commit is not None and not (
            isinstance(commit, str) and COMMIT_PATTERN.fullmatch(commit)):
        return None
    modules = table.get("modules")
    if not isinstance(modules, dict) or not all(
        isinstance(module, str) and is_module(canonical_module(module))
        and _valid_entry(entry)
        for module, entry in modules.items()
    ):
        return None
    # Collapse quoted/plain spellings of one module to a single entry, so
    # a cached table carrying both does not double-count it in the total.
    table["modules"] = {
        canonical_module(module): entry for module, entry in modules.items()
    }
    # The report indexes this field even when the cache predates it.
    table["commit"] = commit
    return table


def total_seconds(table: dict[str, Any]) -> float:
    return sum(entry["seconds"] for entry in table["modules"].values())


def update_table(
    table: dict[str, Any], built: dict[str, dict[str, Any]], commit: str | None, root: pathlib.Path
) -> dict[str, Any]:
    modules = {
        canonical_module(module): entry
        for module, entry in table["modules"].items()
    }
    modules.update(
        {canonical_module(module): entry for module, entry in built.items()})
    modules = {
        module: entry
        for module, entry in sorted(modules.items())
        if is_module(module) and (root / source_path(module)).is_file()
    }
    return {"schema_version": SCHEMA_VERSION,
            "commit": commit if commit is not None else table.get("commit"),
            "modules": modules}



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

def main() -> None:
    # Exact option spellings only: argparse otherwise accepts any
    # unambiguous prefix, so a truncated --com or --ro silently
    # updates (and overwrites) the cached table instead of refusing
    # the mistyped command line.
    parser = argparse.ArgumentParser(
        description=__doc__.split("\n\n")[0], allow_abbrev=False)
    subparsers = parser.add_subparsers(dest="command", required=True)
    update = subparsers.add_parser(
        "update", help="overlay build-log samples onto a table",
        allow_abbrev=False)
    update.add_argument("table", type=pathlib.Path)
    update.add_argument("logs", type=pathlib.Path, nargs="+")
    update.add_argument("--commit", action=_SingleValueAction, help="40-character lowercase Git SHA for this build")
    update.add_argument("--root", action=_SingleValueAction, type=pathlib.Path, default=pathlib.Path("."))
    args = parser.parse_args()
    if args.commit is not None and not COMMIT_PATTERN.fullmatch(args.commit):
        # Writing a non-SHA commit would poison the table: load_table
        # rejects it as corrupt, so the next run would silently drop the
        # whole baseline this update just recorded.
        parser.error("--commit must be a 40-character lowercase Git SHA")
    # is_file, not exists: a directory passed as a log otherwise crashes
    # parse_logs with an IsADirectoryError traceback.
    missing = [str(path) for path in getattr(args, "logs", []) if not path.is_file()]
    if missing:
        parser.error(f"build log not found: {', '.join(missing)}")
    if not args.root.is_dir():
        # ``update_table`` drops every module whose source is missing
        # under ``--root``; a mistyped root therefore emptied the whole
        # cached table and overwrote it instead of failing.
        parser.error(f"module times root is not a directory: {args.root}")

    try:
        # Do not truncate an input log or another file through a table alias,
        # and never overwrite a Lean source with the JSON table: a source is
        # a plain unlinked regular file, so it passes the alias checks.
        if (args.table.suffix.casefold() == ".lean" or args.table.is_symlink()
                or (args.table.exists() and (
                    not args.table.is_file() or args.table.stat().st_nlink > 1
                    or any(args.table.samefile(log) for log in args.logs)))):
            parser.error(f"module times table must be a separate regular file: {args.table}")
        table = load_table(args.table) or empty_table()
        built = parse_logs(args.logs)
    except OSError as error:
        parser.error(f"cannot read module times inputs: {error}")
    updated = update_table(table, built, args.commit, args.root)
    recorded = sum(1 for module in built if module in updated["modules"])
    try:
        args.table.parent.mkdir(parents=True, exist_ok=True)
        args.table.write_text(json.dumps(updated, indent=1, sort_keys=True) + "\n", encoding="utf-8")
    except OSError as error:
        # A table path squatted by a directory, or a parent squatted by a
        # regular file, is a clean parser error like a missing log, not a
        # traceback after the logs were read.
        parser.error(f"cannot write module times table {args.table}: {error}")
    print(
        f"Recorded {recorded} rebuilt modules; table covers {len(updated['modules'])} modules, "
        f"{total_seconds(updated):.0f}s of compile time."
    )


if __name__ == "__main__":
    main()
