#!/usr/bin/env python3
"""Resolve ArkLib paper-review context from citation keys or Lean files."""

from __future__ import annotations

import argparse
import csv
import json
import re
from pathlib import Path, PurePosixPath
from urllib.parse import unquote

from common import DEFAULT_CITATIONS_JSON, DEFAULT_REFERENCES_JSON, REPO_ROOT, canonical_url, resolve_bib_key


def _no_duplicate_keys(pairs: list[tuple[str, object]]) -> dict[str, object]:
    result: dict[str, object] = {}
    for key, value in pairs:
        if key in result:
            raise ValueError(f"duplicate key {key!r}")
        result[key] = value
    return result


def load_json(path: Path) -> dict[str, object]:
    """Load a JSON file, which must hold a top-level object."""

    if not path.is_file():
        # A FIFO/device at a generated-JSON path would block read_text
        # forever; name it instead of hanging. (Missing paths land
        # here too, as the wrapped OSError did before.)
        raise ValueError(f"{path}: not a regular file")
    try:
        payload = json.loads(path.read_text(encoding="utf-8"),
                             object_pairs_hook=_no_duplicate_keys)
    except (OSError, ValueError, RecursionError) as error:
        raise ValueError(f"{path}: {error}") from error
    if not isinstance(payload, dict):
        # Every consumer calls .get on the payload; a top-level list
        # otherwise crashes with an AttributeError traceback instead of
        # naming the malformed generated file.
        raise ValueError(f"{path} does not contain a JSON object")
    return payload


def parse_csv_items(raw_items: list[str]) -> list[str]:
    """Split comma-separated CLI items into a flat list."""

    items: list[str] = []
    for raw in raw_items:
        try:
            parts = next(csv.reader([raw], skipinitialspace=True, strict=True))
        except (csv.Error, StopIteration):
            parts = raw.split(",")
        items.extend(part.strip() for part in parts if part.strip())
    return items


def normalize_repo_path(raw_path: str) -> str | None:
    """Normalize a repository-relative path string, or None if outside the repo.

    Collapses ``.`` and ``..`` segments so equivalent spellings of the
    same file match the same citation-map entry, and never raises for a
    path outside the repository. A ``..`` that would pop past the
    repository root returns None, so an escaping path can never
    normalize into an in-repo path.
    """
    # Remove the whole query or fragment starting at the first delimiter.
    # It can itself contain question marks or hashes. Strip editor line
    # and column numbers before decoding escaped filename characters.
    raw_path = re.split(r"[?#]", raw_path.strip(), maxsplit=1)[0]
    raw_path = re.sub(r":\d+(?::\d+)?$", "", raw_path)
    # A path copied from a GitHub URL is percent-encoded
    # (`Foo%20Bar.lean`); decode after stripping the suffixes above
    # so an encoded `#`/`:` in a filename survives, and before the
    # `..` check so an encoded escape is still rejected.
    raw_path = "/".join(
        unquote(segment).replace("/", "%2F").replace("\\", "%5C")
        for segment in raw_path.replace("\\", "/").split("/")
    )
    path = Path(raw_path)
    if path.is_absolute():
        try:
            return path.resolve().relative_to(REPO_ROOT).as_posix()
        except ValueError:
            return None
    parts: list[str] = []
    for part in PurePosixPath(raw_path.replace("\\", "/")).parts:
        if part in ("", "."):
            continue
        if part == "..":
            if not parts:
                return None
            parts.pop()
        else:
            parts.append(part)
    return "/".join(parts)


def infer_keys_from_files(file_paths: list[str], citations_payload: dict[str, object]) -> set[str]:
    """Infer citation keys from known Lean files."""

    file_map = citations_payload.get("files", {})
    if not isinstance(file_map, dict):
        return set()
    keys: set[str] = set()
    for raw_path in file_paths:
        normalized = normalize_repo_path(raw_path)
        if normalized is None:
            continue
        cited = file_map.get(normalized, [])
        if isinstance(cited, list):
            keys.update(str(item) for item in cited)
    return keys


def build_repo_refs(keys: list[str]) -> list[str]:
    """Build the repository-local context paths for the given citation keys."""

    refs: list[str] = []
    for key in keys:
        if not key or key in {".", ".."} or "/" in key or "\\" in key:
            # Explicit keys are validated against the bibliography, but
            # keys inferred from the citation map are not: a key like
            # "../../../README" would otherwise resolve to a page
            # outside docs/kb/papers and be emitted as repo context.
            continue
        # Lint accepts a paper page whatever case the .md extension uses
        # (`Key.MD`) and source metadata as metadata.yaml; checking only
        # the canonical spellings here dropped both from review context.
        papers_dir = REPO_ROOT / "docs" / "kb" / "papers"
        if papers_dir.is_dir():
            pages = sorted(
                path.name
                for path in papers_dir.iterdir()
                if path.is_file()
                and path.stem == key
                and path.suffix.lower() == ".md"
            )
            refs.extend(f"docs/kb/papers/{name}" for name in pages)
        sources_dir = REPO_ROOT / "docs" / "kb" / "sources" / key
        if sources_dir.is_dir():
            metadata = sorted(
                path.name
                for path in sources_dir.iterdir()
                if path.is_file()
                and path.name.lower() in {"metadata.yml", "metadata.yaml"}
            )
            refs.extend(f"docs/kb/sources/{key}/{name}" for name in metadata)
    return refs


def build_external_refs(keys: list[str], references_payload: dict[str, object]) -> list[str]:
    """Build external URLs for the given citation keys when known."""

    entries = references_payload.get("entries", {})
    if not isinstance(entries, dict):
        return []
    refs: list[str] = []
    for key in keys:
        entry = entries.get(key, {})
        if not isinstance(entry, dict):
            continue
        url = canonical_url(entry)
        if url and any(char == "," or char.isspace() or ord(char) < 0x20
                       or ord(char) == 0x7F for char in url):
            # A URL cannot carry literal whitespace or control
            # characters: one in the generated export (e.g. a newline
            # followed by `repo_context_refs=spoofed`) is not a
            # reference, and emitting it verbatim spoofs extra lines
            # in the shell format and extra bullets in the review
            # format. Fall back to the DOI, as when no URL is present.
            url = canonical_url({"doi": entry.get("doi", "")})
        if url and not any(char == "," or char.isspace() or ord(char) < 0x20
                           or ord(char) == 0x7F for char in url):
            refs.append(url)
    return refs


def unique_in_order(items: list[str]) -> list[str]:
    """Deduplicate while preserving order."""

    seen: set[str] = set()
    result: list[str] = []
    for item in items:
        if item in seen:
            continue
        seen.add(item)
        result.append(item)
    return result


def _unemittable_key(key: str) -> bool:
    """True if a key cannot appear verbatim in the shell format.

    Keys are emitted comma-joined on the ``keys=`` line, so a comma
    splits one key into two and any whitespace (space/tab included,
    not just CR/LF) ends the assignment and starts a new shell word;
    control characters have no place in a BibTeX key either.
    """

    return any(
        char == "," or char.isspace() or ord(char) < 0x20 or ord(char) == 0x7F
        for char in key
    )


def validate_explicit_keys(
    keys: list[str], references_payload: dict[str, object]
) -> list[str]:
    """Canonicalize explicit keys, rejecting ones absent from the export.

    BibTeX matches citation keys case-insensitively (the bib loader
    rejects keys differing only by case, and the citation extractor
    folds case), so ``smith2020`` names the ``Smith2020`` entry and
    resolves to its canonical spelling.
    """

    entries = references_payload.get("entries", {})
    if not isinstance(entries, dict):
        raise SystemExit("references.json is missing an `entries` object")
    canonical: list[str] = []
    unknown: list[str] = []
    unemittable: list[str] = []
    for key in keys:
        resolved = resolve_bib_key(key, entries)
        if resolved is None:
            unknown.append(key)
        elif _unemittable_key(resolved):
            # A bibliography entry whose key carries a space/tab (or a
            # comma/control character) cannot be emitted on the shell
            # format's ``keys=`` line without corrupting it; refuse
            # instead of emitting it verbatim.
            unemittable.append(resolved)
        else:
            canonical.append(resolved)
    if unknown:
        raise SystemExit(
            f"Unknown BibTeX key(s): {', '.join(sorted(unknown))}")
    if unemittable:
        raise SystemExit(
            "BibTeX key(s) cannot be emitted in review context: "
            + ", ".join(repr(key) for key in sorted(unemittable)))
    return canonical


def canonicalize_inferred_keys(
    keys: set[str], references_payload: dict[str, object]
) -> set[str]:
    """Canonicalize inferred keys, dropping ones absent from the export.

    Unlike explicit ``--keys``, inferred keys come from the generated
    citation map and were never checked against the bibliography: a
    case-variant (``smith2020``) missed its entry's refs entirely, and
    a stale or malformed key was emitted verbatim -- a comma or newline
    in one corrupts the shell format's ``keys=`` line, and so does a
    space or tab, which ends the assignment and starts a new shell
    word. Resolve each like an explicit key and drop the ones with no
    bibliography entry or an unemittable spelling.
    """

    entries = references_payload.get("entries", {})
    if not isinstance(entries, dict):
        return set()
    canonical: set[str] = set()
    for key in keys:
        resolved = resolve_bib_key(key, entries)
        if resolved and not _unemittable_key(resolved):
            canonical.add(resolved)
    return canonical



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

    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument(
        "--keys",
        action="append",
        default=[],
        help="Comma-separated BibTeX keys to resolve",
    )
    parser.add_argument(
        "--files",
        action="append",
        default=[],
        help="Comma-separated repository paths to changed Lean files",
    )
    parser.add_argument(
        "--citations-json",
        action=_SingleValueAction,
        type=Path,
        default=DEFAULT_CITATIONS_JSON,
        help="Path to the generated lean-citations.json file",
    )
    parser.add_argument(
        "--references-json",
        action=_SingleValueAction,
        type=Path,
        default=DEFAULT_REFERENCES_JSON,
        help="Path to the generated references.json file",
    )
    parser.add_argument(
        "--format",
        action=_SingleValueAction,
        choices=["shell", "review"],
        default="shell",
        help="Output either shell-friendly lines or a review-comment block",
    )
    return parser.parse_args()


def emit_shell(keys: list[str], repo_refs: list[str], external_refs: list[str]) -> None:
    """Emit shell-friendly output."""

    print(f"keys={','.join(keys)}")
    print(f"repo_context_refs={','.join(repo_refs)}")
    print(f"external_refs={','.join(external_refs)}")


def emit_review(keys: list[str], repo_refs: list[str], external_refs: list[str]) -> None:
    """Emit a block suitable for a `/review` comment body."""

    print("/review")
    if external_refs:
        print("External:")
        for ref in external_refs:
            print(f"- {ref}")
    if repo_refs:
        print("Internal:")
        for ref in repo_refs:
            print(f"- {ref}")
    print("Comments:")
    if keys:
        print(f"Focus on citation-backed review context for: {', '.join(keys)}")
    else:
        print("Focus on citation-backed review context inferred from the supplied files.")


def main() -> int:
    """Entry point."""

    args = parse_args()
    try:
        citations_payload = load_json(args.citations_json)
        references_payload = load_json(args.references_json)
        files = citations_payload.get("files")
        if not isinstance(files, dict) or not all(
                isinstance(keys, list) and all(isinstance(key, str) for key in keys)
                for keys in files.values()):
            raise ValueError(f"{args.citations_json}: expected a files object listing citation keys")
        entries = references_payload.get("entries")
        if not isinstance(entries, dict) or not all(isinstance(v, dict) for v in entries.values()):
            raise ValueError(f"{args.references_json}: expected an entries object of references")
    except (OSError, ValueError) as error:
        raise SystemExit(
            f"Cannot load generated KB JSON: {error}") from error

    explicit_keys = validate_explicit_keys(
        parse_csv_items(args.keys), references_payload)
    file_paths = parse_csv_items(args.files)
    inferred_keys = canonicalize_inferred_keys(
        infer_keys_from_files(file_paths, citations_payload),
        references_payload)
    keys = unique_in_order(explicit_keys + sorted(inferred_keys))

    repo_refs = unique_in_order(build_repo_refs(keys))
    external_refs = unique_in_order(build_external_refs(keys, references_payload))

    if args.format == "shell":
        emit_shell(keys, repo_refs, external_refs)
    else:
        emit_review(keys, repo_refs, external_refs)
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
