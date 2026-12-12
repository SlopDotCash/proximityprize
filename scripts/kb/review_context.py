#!/usr/bin/env python3
"""Resolve ArkLib paper-review context from citation keys or Lean files."""

from __future__ import annotations

import argparse
import json
import re
from pathlib import Path, PurePosixPath
from urllib.parse import unquote

from common import DEFAULT_CITATIONS_JSON, DEFAULT_REFERENCES_JSON, REPO_ROOT


def load_json(path: Path) -> dict[str, object]:
    """Load a JSON file, which must hold a top-level object."""

    payload = json.loads(path.read_text(encoding="utf-8"))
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
        items.extend(part.strip() for part in raw.split(",") if part.strip())
    return items


def normalize_repo_path(raw_path: str) -> str | None:
    """Normalize a repository-relative path string, or None if outside the repo.

    Collapses ``.`` and ``..`` segments so equivalent spellings of the
    same file match the same citation-map entry, and never raises for a
    path outside the repository. A ``..`` that would pop past the
    repository root returns None, so an escaping path can never
    normalize into an in-repo path.
    """
    # A path copied from a GitHub permalink or an editor carries a line
    # anchor (``Foo.lean#L7``, ``Foo.lean?plain=1#L7``) or a
    # ``:line:col`` suffix; the citation map keys the bare path, so the
    # suffixed spelling inferred no keys at all.
    raw_path = re.sub(r"#L\d+(?:-L?\d+)?$", "", raw_path.strip())
    if "?plain=" in raw_path:
        raw_path = re.sub(r"\?[^#]*$", "", raw_path)
    raw_path = re.sub(r":\d+(?::\d+)?$", "", raw_path)
    # A path copied from a GitHub URL is percent-encoded
    # (`Foo%20Bar.lean`); decode after stripping the suffixes above
    # so an encoded `#`/`:` in a filename survives, and before the
    # `..` check so an encoded escape is still rejected.
    raw_path = unquote(raw_path)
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



def _unwrap_latex_url(value: str) -> str:
    """Strip LaTeX/BibTeX wrappers from a url or doi field value.

    Exports spell the field ``\\url{https://...}``,
    ``\\href{https://...}{text}``, or protect it with an extra brace
    layer (``{{https://...}}``, preserved by the bib parser as a
    leading ``{``); the wrapper is markup, not part of the reference.
    """
    value = value.strip()
    while True:
        href = re.match(r"^\\href\{([^{}]+)\}\{.*\}$", value, re.DOTALL)
        if href:
            value = href.group(1).strip()
            continue
        url = re.match(r"^\\url\{(.+)\}$", value, re.DOTALL)
        if url:
            value = url.group(1).strip()
            continue
        if value.startswith("{") and value.endswith("}"):
            depth = 0
            outer = True
            for index, char in enumerate(value):
                if char == "{":
                    depth += 1
                elif char == "}":
                    depth -= 1
                    if depth == 0 and index != len(value) - 1:
                        outer = False
                        break
            if outer and depth == 0:
                value = value[1:-1].strip()
                continue
        return value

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
        url = _unwrap_latex_url(str(entry.get("url", "")))
        if not url:
            # Several committed entries carry a DOI but no URL; the DOI
            # resolver is their external reference, not no reference.
            doi = _unwrap_latex_url(str(entry.get("doi", "")))
            # BibTeX exports also spell the field "doi:10.x/y" or as a full
            # resolver URL; prefixing those again yields an unresolvable
            # https://doi.org/https://doi.org/10.x/y reference.
            doi = re.sub(
                r"^(?:https?://)?(?:dx\.)?doi\.org/|^(?:urn:)?doi:\s*",
                "",
                doi,
                flags=re.IGNORECASE,
            )
            url = f"https://doi.org/{doi}" if doi else ""
        if url:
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


def validate_explicit_keys(keys: list[str], references_payload: dict[str, object]) -> None:
    """Reject explicit keys that are not present in the bibliography export."""

    entries = references_payload.get("entries", {})
    if not isinstance(entries, dict):
        raise SystemExit("references.json is missing an `entries` object")
    unknown = sorted(key for key in keys if key not in entries)
    if unknown:
        raise SystemExit(f"Unknown BibTeX key(s): {', '.join(unknown)}")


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
        type=Path,
        default=DEFAULT_CITATIONS_JSON,
        help="Path to the generated lean-citations.json file",
    )
    parser.add_argument(
        "--references-json",
        type=Path,
        default=DEFAULT_REFERENCES_JSON,
        help="Path to the generated references.json file",
    )
    parser.add_argument(
        "--format",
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
    citations_payload = load_json(args.citations_json.resolve())
    references_payload = load_json(args.references_json.resolve())

    explicit_keys = parse_csv_items(args.keys)
    validate_explicit_keys(explicit_keys, references_payload)
    file_paths = parse_csv_items(args.files)
    inferred_keys = infer_keys_from_files(file_paths, citations_payload)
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
