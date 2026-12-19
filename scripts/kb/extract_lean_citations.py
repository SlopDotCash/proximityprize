#!/usr/bin/env -S uv run --no-project --python 3.12 python
"""Generate a map from ArkLib Lean files to cited BibTeX keys."""

from __future__ import annotations

import argparse
from collections.abc import Iterator
from pathlib import Path, PurePosixPath
import json
import re
import sys

from common import (
    DEFAULT_BIB_PATH,
    DEFAULT_CITATIONS_JSON,
    DEFAULT_LEAN_ROOTS,
    DEFAULT_REFERENCES_JSON,
    REPO_ROOT,
    load_bib_entries,
    write_json,
)


def _no_duplicate_keys(pairs: list[tuple[str, object]]) -> dict[str, object]:
    result: dict[str, object] = {}
    for key, value in pairs:
        if key in result:
            raise ValueError(f"duplicate key {key!r}")
        result[key] = value
    return result


def load_reference_keys(references_json: Path, bib_path: Path) -> list[str]:
    """Load known BibTeX keys from references.json, falling back to references.bib."""

    if references_json.exists():
        if not references_json.is_file():
            # A FIFO/device squatting on the generated path would block
            # read_text forever; refuse like a malformed export instead
            # of hanging (or silently falling back to the .bib).
            raise ValueError(
                f"{references_json} is not a regular file; "
                "regenerate it with sync_from_bib.py")
        try:
            payload = json.loads(references_json.read_text(encoding="utf-8"),
                                 object_pairs_hook=_no_duplicate_keys)
        except (ValueError, RecursionError) as error:
            # A deeply nested export makes the decoder raise
            # RecursionError, which is not a ValueError, so it escaped
            # main's named-refusal handler as a traceback; a plain syntax
            # error likewise named no file. Both are a malformed export
            # to regenerate, like the missing-entries case below.
            raise ValueError(
                f"{references_json} is not valid JSON ({error}); "
                "regenerate it with sync_from_bib.py") from error
        entries = payload.get("entries") if isinstance(payload, dict) else None
        if not isinstance(entries, dict) or not entries:
            # A malformed export must not degrade into char-by-char keys
            # (entries="abc") or an empty key set that writes an empty
            # citation map over the good one.
            raise ValueError(
                f"{references_json} is missing an `entries` object; "
                "regenerate it with sync_from_bib.py")
        return sorted(entries)
    keys = sorted(entry.key for entry in load_bib_entries(bib_path))
    if not keys:
        raise ValueError(
            f"{bib_path} contains no bibliography entries; "
            "regenerate it with sync_from_bib.py")
    return keys


def reference_source(path: Path) -> str:
    """Repo-relative source path, or the absolute path if outside the repo."""
    try:
        return path.relative_to(REPO_ROOT).as_posix()
    except ValueError:
        return path.as_posix()


# The shared Lean lexer lives in scripts/, one level above this module
# (same convention as extract_declarations.py).
sys.path.insert(0, str(Path(__file__).resolve().parents[1]))

import lean_lexer  # noqa: E402


def _bracket_groups(text: str) -> Iterator[str]:
    """Contents of every balanced ``[...]`` group, outermost included.

    A locator may itself be bracketed (``[BCIKS20, Theorem [5]]``), so the
    outer group is a citation group too; matching only bracket-free spans
    saw ``[5]`` alone and dropped the key. An unbalanced ``[`` yields no
    group, so it cannot swallow a later citation, and a stray ``]`` is
    ignored. Groups nested deeper than a few levels are code structure,
    not citations: only leaf groups are yielded there, which also keeps
    the total yielded text linear in the input instead of quadratic in
    the nesting depth.
    """

    stack: list[list] = []  # [open index, contains a nested group]
    for index, char in enumerate(text):
        if char == "[":
            if stack:
                stack[-1][1] = True
            stack.append([index, False])
        elif char == "]" and stack:
            start, nested = stack.pop()
            if len(stack) < 8 or not nested:
                yield text[start + 1:index]


def mask_literals(text: str) -> str:
    """Blank string/char literal characters, keeping comments and code.

    A bracketed key inside a literal (`def s := "[Smith2020]"`) is data,
    not a citation; citations live in comments and docstrings, which stay
    visible. Newlines are kept so offsets do not shift.
    """

    kind = bytes(lean_lexer.lex(text).kind)
    keep = kind.translate(bytes.maketrans(
        bytes([lean_lexer.CODE, lean_lexer.COMMENT, lean_lexer.LITERAL]),
        b"\x01\x01\x00"))
    return lean_lexer.blank(text, keep)


def extract_bracket_keys(text: str, keys: set[str]) -> set[str]:
    """Keys cited in a bracket group of ``text``.

    A key counts when it is the leading token of a comma- or semicolon-separated
    segment inside a ``[...]`` group. Besides the bare ``[KEY]`` form this
    catches locator citations (``[KEY Thm 1.1]``, ``[KEY, Claim 5.4]``) and
    multi-key lists (``[KEY1, KEY2]``), which a bare-``[KEY]`` match misses.
    A locator may itself be bracketed (``[KEY, Theorem [5]]``): every
    balanced group, outermost included, is scanned, while an unbalanced
    ``[`` in prose yields no group and so cannot swallow a later citation.
    Unbracketed prose mentions of a key are out of scope.
    """

    cited: set[str] = set()
    # BibTeX matches citation keys case-insensitively (load_bib_entries
    # rejects keys differing only by case), so [smith2020] cites the
    # Smith2020 entry; record it under the canonical spelling. An exact
    # match still wins if a caller passes case variants of one key.
    folded: dict[str, str] = {}
    for key in sorted(keys):
        folded.setdefault(key.lower(), key)
    for group in _bracket_groups(text):
        # `and` joins keys in any case (`[Smith2020 AND Jones2021]`):
        # the leading-word check below already folds case for the
        # comma spelling (`[Smith2020, AND Jones2021]`), so the bare
        # spelling must not swallow the second key as locator text.
        for segment in re.split(r"[,;]|\s+(?:and|&)\s+", group,
                                flags=re.IGNORECASE):
            words = segment.strip().split(None, 1)
            if words and words[0].lower() in ('and', '&'):
                words = words[1].split(None, 1) if len(words) > 1 else []
            # Keep the raw token: a BibTeX key may itself end in ':' or
            # '.' (the scaffold's safe-key pattern allows both), so
            # stripping here made [a:] match no key -- or the different
            # key `a` when both exist. The locator spelling
            # ([Smith2020: Thm 1.1]) is tried as a fallback below.
            token = words[0] if words else ''
            # A slash-separated pair ([GW13/KSY14], as committed
            # sources cite them) names both keys; an exact match wins
            # first, since a BibTeX key may itself contain a slash.
            candidates = [token]
            if token.lower() not in folded and '/' in token:
                # Try the whole citation key, including a literal slash,
                # before interpreting either spelling as a pair. Keep
                # punctuation on an exact key in the final position.
                stripped = token.rstrip(':.')
                if stripped.lower() in folded:
                    cited.add(stripped if stripped in keys else folded[stripped.lower()])
                    continue
                parts = token.split('/')
                if parts[-1].lower() not in folded:
                    parts[-1] = parts[-1].rstrip(':.')
                # A bracketed path ([`ArkLib/Data/CodingTheory/...`])
                # also contains slashes, and a path component may fold
                # to a key (CodingTheory/codingtheory): only split a
                # pair whose parts are both keys, or one key beside a
                # digit-bearing key-shaped name ([AHIV17/BKS18], where
                # AHIV17 has no bibliography entry yet).
                if all(part.lower() in folded for part in parts) or (
                    len(parts) == 2
                    and sum(part.lower() in folded for part in parts) == 1
                    and all(re.fullmatch(r'[A-Za-z][A-Za-z0-9_:-]*', part)
                            and any(char.isdigit() for char in part)
                            for part in parts)
                ):
                    candidates = parts
            if candidates == [token] and token.lower() not in folded \
                    and "&" in token:
                # An ampersand-joined pair without spaces
                # ([Smith2020&Jones2021]) names both keys, like the
                # spaced spelling the segment split above handles and
                # the slash pair; an exact key containing "&" wins
                # first, as with a slash.
                stripped = token.rstrip(':.')
                if stripped.lower() in folded:
                    cited.add(stripped if stripped in keys
                              else folded[stripped.lower()])
                    continue
                parts = token.split("&")
                if parts[-1].lower() not in folded:
                    parts[-1] = parts[-1].rstrip(':.')
                if all(part.lower() in folded for part in parts) or (
                    len(parts) == 2
                    and sum(part.lower() in folded for part in parts) == 1
                    and all(re.fullmatch(r'[A-Za-z][A-Za-z0-9_:-]*', part)
                            and any(char.isdigit() for char in part)
                            for part in parts)
                ):
                    candidates = parts
            if len(words) > 1 and (token.lower() in folded
                                   or token.rstrip(':.').lower() in folded):
                for extra in words[1].split():
                    if extra.rstrip(':.').lower() not in folded:
                        break
                    candidates.append(extra)
            for candidate in candidates:
                for spelling in (candidate, candidate.rstrip(':.')):
                    if spelling in keys:
                        cited.add(spelling)
                        break
                    if spelling.lower() in folded:
                        cited.add(folded[spelling.lower()])
                        break
    return cited


def extract_citations(lean_roots: Path | list[Path], keys: list[str]) -> dict[str, object]:
    """Scan Lean files and build file-to-key and key-to-file maps."""

    roots = [lean_roots] if isinstance(lean_roots, Path) else lean_roots
    key_set = set(keys)
    file_map: dict[str, list[str]] = {}
    key_map: dict[str, list[str]] = {key: [] for key in keys}

    files = sorted(
        ((lean_file, root.parent) for root in roots for lean_file in root.rglob("*.lean")),
        key=lambda pair: PurePosixPath(pair[0].as_posix()),
    )
    seen_files: set[Path] = set()
    for lean_file, base in files:
        # rglob also yields non-files named *.lean: a directory or
        # broken symlink aborted the whole map on read, and a FIFO
        # would block it forever. Only regular files (including
        # symlinks to one) are sources.
        if not lean_file.is_file():
            continue
        # Overlapping roots (e.g. ArkLib and ArkLib/Research) reach the same
        # file twice under different relative paths; count it once.
        resolved = lean_file.resolve()
        if resolved in seen_files:
            continue
        seen_files.add(resolved)
        # A stray non-UTF-8 byte in one file's comment must not abort
        # the whole citation map; the declaration catalog and the probe
        # audit already read sources with errors="replace".
        text = lean_file.read_text(encoding="utf-8", errors="replace")
        # Lexing every file is the expensive path, but the masked text is
        # the authoritative one whenever a literal can occur: blanking a
        # literal can also complete a bracket span the raw text broke
        # (`[Smith2020, "[main]"]`), so gating the masked pass on raw
        # citations made a file's map depend on its other citations.
        # Without a quote character no literal exists and masking is a
        # no-op, so those files keep the cheap raw pass.
        if "[" in text and ('"' in text or "'" in text):
            citations = sorted(
                extract_bracket_keys(mask_literals(text), key_set))
        else:
            citations = sorted(extract_bracket_keys(text, key_set))
        if not citations:
            continue
        rel_path = lean_file.relative_to(base).as_posix()
        if rel_path in file_map:
            # Two distinct roots can claim the same relative path
            # (a/ArkLib/Foo.lean and b/ArkLib/Foo.lean). The payload
            # cannot represent both: overwriting would drop one file's
            # citations while key_map double-counts the shared path.
            raise ValueError(
                f"Lean roots produce the same citation path {rel_path!r} "
                f"for different files; scan them separately")
        file_map[rel_path] = citations
        for key in citations:
            key_map[key].append(rel_path)

    used_key_map = {key: paths for key, paths in key_map.items() if paths}
    counts = {
        "files_with_citations": len(file_map),
        "keys_cited": len(used_key_map),
        "total_citation_edges": sum(len(paths) for paths in used_key_map.values()),
    }
    return {
        "counts": counts,
        "files": file_map,
        "keys": used_key_map,
        "lean_roots": [root.name for root in roots],
    }


def parse_args() -> argparse.Namespace:
    """Parse CLI arguments."""

    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument(
        "--lean-root",
        type=Path,
        nargs="+",
        default=DEFAULT_LEAN_ROOTS,
        help="Root directories to scan for .lean files (default: ArkLib (including research and tests))",
    )
    parser.add_argument(
        "--references-json",
        type=Path,
        default=DEFAULT_REFERENCES_JSON,
        help="Path to the generated references.json file",
    )
    parser.add_argument(
        "--bib",
        type=Path,
        default=DEFAULT_BIB_PATH,
        help="Fallback path to references.bib if references.json does not exist",
    )
    parser.add_argument(
        "--output",
        type=Path,
        default=DEFAULT_CITATIONS_JSON,
        help="Output path for the generated lean-citations.json",
    )
    return parser.parse_args()


def main() -> int:
    """Entry point."""

    args = parse_args()
    if args.output.is_symlink():
        # Resolving first and writing the resolved path followed the
        # link and overwrote its target -- a file the caller never
        # named -- or created the dangling target elsewhere. The
        # sibling kb generators (sync_from_bib, extract_declarations,
        # find_dedup_candidates) already refuse a linked output.
        raise SystemExit(f"Refusing linked citation output: {args.output}")
    try:
        lean_roots = [root.resolve() for root in args.lean_root]
        references_json = args.references_json.resolve()
        bib_path = args.bib.resolve()
        output_path = args.output.resolve()
    except (OSError, RuntimeError) as error:
        raise SystemExit(f"Cannot resolve citation paths: {error}") from error
    missing = [root for root in lean_roots if not root.is_dir()]
    if missing:
        raise SystemExit(
            "Missing lean roots: " + ", ".join(str(root) for root in missing)
        )
    for input_path in (references_json, bib_path):
        if output_path == input_path or (
            input_path.is_file() and output_path.is_file()
            and input_path.samefile(output_path)
        ):
            # Writing the citation map over the references export or
            # bibliography it was built from destroys that input.
            raise SystemExit(
                f"Refusing to overwrite citation input: {input_path}")
    if output_path.exists() and (not output_path.is_file() or output_path.stat().st_nlink > 1):
        raise SystemExit(f"Refusing linked or non-regular citation output: {output_path}")
    if output_path.suffix.casefold() == ".lean":
        # The citation map is JSON; writing it over a Lean source
        # destroys that source, and a not-yet-existing *.lean output
        # inside a scanned root would be scanned as a source -- JSON
        # and all -- on the next run. Refusing only under a scanned
        # root left the sources outside it unprotected: the default
        # root is ArkLib/, so --output ArkLib.lean (the top-level
        # module) or scripts/AxiomSweep.lean passed and was replaced
        # with the map. output_path is resolved, so a symlink alias
        # to a .lean file lands here too. This matches the sibling
        # extract_declarations.py, which refuses any .lean output.
        raise SystemExit(
            f"Refusing to overwrite Lean source with citation map: "
            f"{output_path}")
    try:
        keys = load_reference_keys(references_json, bib_path)
        payload = extract_citations(lean_roots, keys)
    except (OSError, ValueError) as error:
        # Malformed references export, missing fallback .bib, or a
        # root collision: named refusals, not tracebacks.
        raise SystemExit(str(error)) from error
    payload["reference_source"] = reference_source(
        references_json if references_json.exists() else bib_path
    )
    try:
        write_json(output_path, payload)
    except OSError as error:
        raise SystemExit(
            f"Cannot write citation map to {output_path}: {error}"
        ) from error
    print(
        "Wrote citation map with "
        f"{payload['counts']['files_with_citations']} files and "
        f"{payload['counts']['keys_cited']} cited keys to {args.output}"
    )
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
