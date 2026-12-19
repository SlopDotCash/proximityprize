#!/usr/bin/env -S uv run --no-project --python 3.12 python
"""Write and validate attribution metadata for ArkLib build-timing artifacts."""

from __future__ import annotations

import argparse
import hashlib
import json
import os
import pathlib
import re
import subprocess
import unicodedata
from typing import Any


SCHEMA_VERSION = 1
SHA_PATTERN = re.compile(r"^[0-9a-f]{40}$")


class MetadataError(ValueError):
    """Raised when timing metadata is malformed or uses an unsupported schema."""


def _has_control_character(value: str) -> bool:
    return any(unicodedata.category(character) == "Cc" for character in value)


def _optional_string(value: str | None) -> str | None:
    # A whitespace-only value (a blank CI variable padded with spaces) is
    # the absent spelling too: keeping " " as a cache key or image name
    # recorded an attribution value no writer produces and the report
    # renders as a blank. Surrounding whitespace is likewise never part
    # of these values, so strip it rather than recording it. An embedded
    # control character (a newline, NUL or escape sequence inside the
    # value) is not an absent spelling either: no writer produces one in
    # a cache key, image name or SHA, and the report would carry it into
    # the bot comment, so refuse it instead of recording it.
    if not value:
        return None
    stripped = value.strip()
    if stripped and _has_control_character(stripped):
        raise MetadataError("timing metadata strings must not contain "
                            "control characters")
    return stripped or None


def _optional_sha(value: str | None, field: str) -> str | None:
    # validate_metadata feeds this untrusted JSON values; a non-string SHA
    # must raise MetadataError, not TypeError from the regex match.
    if value is not None and not isinstance(value, str):
        raise MetadataError(f"{field} must be a 40-character lowercase Git SHA")
    value = _optional_string(value)
    if value is not None and not SHA_PATTERN.fullmatch(value):
        raise MetadataError(f"{field} must be a 40-character lowercase Git SHA")
    return value


def _parse_optional_bool(value: str | None) -> bool | None:
    value = _optional_string(value)
    if value is None:
        return None
    lowered = value.lower()
    if lowered == "true":
        return True
    if lowered == "false":
        return False
    raise MetadataError("BUILD_TIMING_CACHE_EXACT_HIT must be true, false, or empty")


def _positive_int(value: str | int | None, field: str, *, optional: bool = False) -> int | None:
    if value is None and optional:
        return None
    # `int()` silently truncates a float (`int(1.5) == 1`), so a float must be
    # rejected, not parsed: the recorded value would not be the written one.
    # A float is never a positive integer, even an integral one (1.0): JSON
    # `1.0` is a malformed type, as with schema versions. JSON `1e999` loads
    # as inf, and int(inf) would escape as OverflowError past MetadataError
    # handlers.
    if isinstance(value, bool) or isinstance(value, float):
        raise MetadataError(f"{field} must be a positive integer")
    # `int()` also accepts spellings no writer here produces -- underscore
    # separators (`1_000`), a leading `+`, surrounding whitespace, and
    # non-ASCII decimal digits -- silently rewriting the recorded value.
    if isinstance(value, str) and not re.fullmatch(r"[0-9]+", value):
        raise MetadataError(f"{field} must be a positive integer")
    try:
        parsed = int(value)  # type: ignore[arg-type]
    except (TypeError, ValueError, OverflowError) as error:
        raise MetadataError(f"{field} must be a positive integer") from error
    if parsed <= 0:
        raise MetadataError(f"{field} must be a positive integer")
    return parsed


def _string(value: Any, field: str, *, optional: bool = False) -> str | None:
    if value is None and optional:
        return None
    # Whitespace-only is empty for these fields: " " as the event, ref or
    # runner OS passed validation and rendered as a blank attribution,
    # and a padded value (" push") is a spelling no writer produces. An
    # embedded control character ("push\ninjected", an escape sequence
    # in the runner OS) is likewise a spelling no writer produces, and
    # the report only blanks CR/LF, so the rest would reach the bot
    # comment verbatim.
    if (not isinstance(value, str) or not value or value != value.strip()
            or _has_control_character(value)):
        raise MetadataError(f"{field} must be a non-empty string "
                            "without control characters")
    return value


def _mapping(value: Any, field: str) -> dict[str, Any]:
    if not isinstance(value, dict):
        raise MetadataError(f"{field} must be an object")
    return value


def _require_keys(mapping: dict[str, Any], section: str, keys: tuple[str, ...]) -> None:
    """Require every key the builder writes to be present (a null value is fine).

    The report reads these keys directly, so a missing key passes validation
    here and then crashes the report with `KeyError` instead of the designed
    attribution note for a bad artifact.
    """
    for key in keys:
        if key not in mapping:
            raise MetadataError(f"{section}.{key} must be present")


def _checkout_sha() -> str:
    # A whitespace-only value is the absent spelling too (see
    # _optional_string): the empty string already falls back to
    # `git rev-parse HEAD`, but " " was truthy, so it suppressed the
    # fallback and _optional_sha then normalised it to None -- the
    # artifact lost its checkout attribution to a blank CI variable
    # instead of recording the commit that was actually checked out.
    supplied = _optional_string(os.environ.get("BUILD_TIMING_CHECKOUT_SHA"))
    if supplied:
        return supplied
    return subprocess.run(
        ["git", "rev-parse", "HEAD"],
        check=True,
        capture_output=True,
        text=True,
    ).stdout.strip()


def _manifest_sha256(path: pathlib.Path) -> str:
    digest = hashlib.sha256()
    with path.open("rb") as handle:
        for chunk in iter(lambda: handle.read(1024 * 1024), b""):
            digest.update(chunk)
    return digest.hexdigest()


def build_metadata() -> dict[str, Any]:
    manifest_path = pathlib.Path(os.environ.get("BUILD_TIMING_MANIFEST", "lake-manifest.json"))
    if not manifest_path.is_file():
        raise MetadataError(f"dependency manifest not found: {manifest_path}")

    metadata = {
        "schema_version": SCHEMA_VERSION,
        "run": {
            "id": _positive_int(os.environ.get("BUILD_TIMING_RUN_ID"), "run.id"),
            "attempt": _positive_int(
                os.environ.get("BUILD_TIMING_RUN_ATTEMPT"), "run.attempt"
            ),
            "event": _string(os.environ.get("BUILD_TIMING_EVENT"), "run.event"),
        },
        "git": {
            "head_sha": _optional_sha(os.environ.get("BUILD_TIMING_HEAD_SHA"), "git.head_sha"),
            "checkout_sha": _optional_sha(_checkout_sha(), "git.checkout_sha"),
            "base_sha": _optional_sha(os.environ.get("BUILD_TIMING_BASE_SHA"), "git.base_sha"),
            "ref": _string(os.environ.get("BUILD_TIMING_REF"), "git.ref"),
        },
        "dependencies": {
            "lake_manifest_sha256": _manifest_sha256(manifest_path),
        },
        "cache": {
            "primary_key": _optional_string(os.environ.get("BUILD_TIMING_CACHE_PRIMARY_KEY")),
            "matched_key": _optional_string(os.environ.get("BUILD_TIMING_CACHE_MATCHED_KEY")),
            "exact_hit": _parse_optional_bool(os.environ.get("BUILD_TIMING_CACHE_EXACT_HIT")),
        },
        "runner": {
            "os": _string(os.environ.get("RUNNER_OS"), "runner.os"),
            "arch": _string(os.environ.get("RUNNER_ARCH"), "runner.arch"),
            "image_os": _optional_string(os.environ.get("ImageOS")),
            "image_version": _optional_string(os.environ.get("ImageVersion")),
            "cores": os.cpu_count(),
        },
    }
    return validate_metadata(metadata)


def validate_metadata(value: Any) -> dict[str, Any]:
    root = _mapping(value, "metadata")
    version = root.get("schema_version")
    # A plain equality check would accept a malformed schema version: bool is a
    # subclass of int and float compares equal to int, so True == 1 and 1.0 == 1.
    if isinstance(version, bool) or not isinstance(version, int) or version != SCHEMA_VERSION:
        raise MetadataError(
            f"unsupported timing metadata schema {version!r}; "
            f"expected {SCHEMA_VERSION}"
        )

    run = _mapping(root.get("run"), "run")
    git = _mapping(root.get("git"), "git")
    dependencies = _mapping(root.get("dependencies"), "dependencies")
    cache = _mapping(root.get("cache"), "cache")
    runner = _mapping(root.get("runner"), "runner")

    _require_keys(git, "git", ("head_sha", "checkout_sha", "base_sha"))
    _require_keys(cache, "cache", ("primary_key", "matched_key", "exact_hit"))
    _require_keys(runner, "runner", ("image_os", "image_version", "cores"))

    run["id"] = _positive_int(run.get("id"), "run.id")
    run["attempt"] = _positive_int(run.get("attempt"), "run.attempt")
    _string(run.get("event"), "run.event")
    # Assign the normalised value: an empty-string SHA is the absent
    # spelling _optional_sha maps to None, and discarding the result let
    # "" pass validation still carrying a value no writer produces.
    git["head_sha"] = _optional_sha(git.get("head_sha"), "git.head_sha")
    git["checkout_sha"] = _optional_sha(git.get("checkout_sha"), "git.checkout_sha")
    git["base_sha"] = _optional_sha(git.get("base_sha"), "git.base_sha")
    _string(git.get("ref"), "git.ref")

    manifest_hash = _string(
        dependencies.get("lake_manifest_sha256"), "dependencies.lake_manifest_sha256"
    )
    if manifest_hash is None or not re.fullmatch(r"[0-9a-f]{64}", manifest_hash):
        raise MetadataError("dependencies.lake_manifest_sha256 must be a SHA-256 digest")

    for field in ("primary_key", "matched_key"):
        if cache.get(field) is not None:
            _string(cache.get(field), f"cache.{field}")
    if cache.get("exact_hit") is not None and not isinstance(cache.get("exact_hit"), bool):
        raise MetadataError("cache.exact_hit must be true, false, or null")

    _string(runner.get("os"), "runner.os")
    _string(runner.get("arch"), "runner.arch")
    for field in ("image_os", "image_version"):
        if runner.get(field) is not None:
            _string(runner.get(field), f"runner.{field}")
    if "cores" in runner:
            runner["cores"] = _positive_int(runner.get("cores"), "runner.cores", optional=True)
    return root


def _no_duplicate_keys(pairs: list[tuple[str, Any]]) -> dict[str, Any]:
    """Build a JSON object, rejecting duplicate keys instead of keeping the last.

    Plain `json.loads` keeps the last duplicate silently, so an artifact
    carrying two `schema_version` or `git.head_sha` values validated (and
    was attributed by the report) as whichever happened to come last.
    The writer never emits duplicates; `scripts/kb/check_generated.py`
    and the downstream-import remap reject them the same way.
    """
    result: dict[str, Any] = {}
    for key, value in pairs:
        if key in result:
            raise MetadataError(f"duplicate key {key!r} in timing metadata")
        result[key] = value
    return result


def load_metadata(path: pathlib.Path) -> dict[str, Any]:
    try:
        value = json.loads(path.read_text(encoding="utf-8"),
                           object_pairs_hook=_no_duplicate_keys)
    except (OSError, UnicodeDecodeError, ValueError, RecursionError) as error:
        # A non-UTF-8 artifact is malformed metadata like a JSON syntax
        # error: the report catches MetadataError to print its attribution
        # note, so a raw UnicodeDecodeError would crash it instead. Deeply
        # nested JSON likewise raises RecursionError from the decoder, not
        # JSONDecodeError, and an integer over the digit limit raises plain
        # ValueError; both must take the same malformed-artifact path.
        raise MetadataError(f"cannot read timing metadata: {error}") from error
    return validate_metadata(value)


def write_metadata(path: pathlib.Path) -> None:
    metadata = build_metadata()
    # Refuse an output that is not a plain file of its own: a FIFO blocks
    # write_text forever, a symlink or hard link writes through to some
    # other file, and the manifest path itself would replace
    # lake-manifest.json with the metadata that merely hashes it. A Lean
    # source is a plain unlinked file, so it needs its own refusal: the
    # metadata JSON would overwrite the source it merely times.
    manifest_path = pathlib.Path(
        os.environ.get("BUILD_TIMING_MANIFEST", "lake-manifest.json"))
    if path.suffix.casefold() == ".lean" or path.is_symlink() or (
            path.exists() and (
                not path.is_file() or path.stat().st_nlink > 1
                or (manifest_path.exists()
                    and path.samefile(manifest_path)))):
        raise MetadataError(
            f"timing metadata output must be a separate regular file: {path}")
    path.parent.mkdir(parents=True, exist_ok=True)
    path.write_text(json.dumps(metadata, indent=2, sort_keys=True) + "\n", encoding="utf-8")


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("output", type=pathlib.Path, help="metadata JSON output path")
    args = parser.parse_args()
    try:
        write_metadata(args.output)
    except (MetadataError, OSError, subprocess.CalledProcessError) as error:
        parser.error(str(error))


if __name__ == "__main__":
    main()
