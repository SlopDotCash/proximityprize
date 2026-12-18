#!/usr/bin/env python3
"""Scaffold a paper page and source metadata file from a BibTeX key."""

from __future__ import annotations

import argparse
import json
import re
import sys
from pathlib import Path

from common import DEFAULT_BIB_PATH, DEFAULT_REFERENCES_JSON, REPO_ROOT, canonical_url, load_bib_entries, resolve_bib_key


PAPERS_DIR = REPO_ROOT / "docs" / "kb" / "papers"
SOURCES_DIR = REPO_ROOT / "docs" / "kb" / "sources"
# Keys become path components below; anything else (separators, "..",
# absolute paths, controls) would scaffold files outside the KB tree.
_SAFE_KEY = re.compile(r"[A-Za-z0-9_][A-Za-z0-9_.:-]*\Z")


def yaml_quote(value: str) -> str:
    """Quote a string for the simple YAML metadata files used by the KB."""

    return json.dumps(value)


def _text_field(entry: dict[str, object], field: str) -> str:
    """A bibliography text field, or "" when it holds no text.

    ``canonical_url`` already ignores a null/list url or doi in a
    malformed references payload; running ``str()`` over title/year
    here scaffolded ``title: "None"`` (or ``"['x']"`` in the metadata
    notes) as if it were the paper's real title. A numeric year is
    real data, so it keeps its spelling; a bool is not a year.
    """

    value = entry.get(field, "")
    if isinstance(value, str):
        return value
    if field == "year" and type(value) is int:
        return str(value)
    return ""


def _no_duplicate_keys(pairs: list[tuple[str, object]]) -> dict[str, object]:
    result: dict[str, object] = {}
    for key, value in pairs:
        if key in result:
            raise ValueError(f"duplicate key {key!r}")
        result[key] = value
    return result


def load_entries(references_json: Path, bib_path: Path) -> dict[str, dict[str, object]]:
    """Load bibliography entries keyed by BibTeX key."""

    if references_json.exists():
        if not references_json.is_file():
            # A FIFO/device squatting on the generated path would block
            # read_text forever; refuse like a malformed export instead
            # of hanging (or silently falling back to the .bib).
            raise ValueError(
                f"{references_json} is not a regular file; "
                "regenerate it with sync_from_bib.py")
        try:
            payload = json.loads(
                references_json.read_text(encoding="utf-8"),
                object_pairs_hook=_no_duplicate_keys,
            )
        except ValueError as error:
            raise ValueError(
                f"{references_json} is not a valid references export ({error}); "
                "regenerate it with sync_from_bib.py") from error
        entries = payload.get("entries") if isinstance(payload, dict) else None
        if not isinstance(entries, dict) or not all(
            isinstance(value, dict) for value in entries.values()
        ):
            # A malformed export must fail with the regenerate hint the
            # other kb loaders give, not an AttributeError traceback (or
            # a crash later, when a non-object entry is templated).
            raise ValueError(
                f"{references_json} is missing an `entries` object; "
                "regenerate it with sync_from_bib.py")
        return {str(key): value for key, value in entries.items()}
    return {entry.key: entry.to_json() for entry in load_bib_entries(bib_path)}


def build_paper_template(
    key: str, entry: dict[str, object], metadata_name: str = "metadata.yml"
) -> str:
    """Build the initial paper page template."""

    title = _text_field(entry, "title")
    year = _text_field(entry, "year")
    url = canonical_url(entry)
    # Quote like title/year: a URL containing " #" would read back
    # truncated at the YAML comment, and ": " is invalid plain YAML
    # (lint_plain_yaml_scalars rejects the scaffolded page).
    canonical_url_line = f"canonical_url: {yaml_quote(url)}\n" if url else ""
    return (
        "---\n"
        "kind: paper\n"
        # Quote like title/year: _SAFE_KEY allows a trailing colon
        # (``bibkey: a:`` is invalid YAML) and number/bool/null-shaped
        # keys (``2024``, ``true``) would read back as non-strings.
        f"bibkey: {yaml_quote(key)}\n"
        f"title: {yaml_quote(title)}\n"
        f"year: {yaml_quote(year)}\n"
        "bib_source: website/blueprint/src/references.bib\n"
        f"{canonical_url_line}"
        f"source_metadata: ../sources/{key}/{metadata_name}\n"
        "status: stub\n"
        "---\n\n"
        f"# {key}\n\n"
        "## At A Glance\n\n"
        "TODO: summarize the paper in ArkLib terms.\n\n"
        "## What ArkLib Uses From This Paper\n\n"
        "TODO: list the main definitions, theorems, or protocol ideas ArkLib relies on.\n\n"
        "## Main ArkLib Touchpoints\n\n"
        "TODO: add the relevant Lean modules or doc pages.\n\n"
        "## Version Notes\n\n"
        "TODO: record version lineage, duplicate keys, or publication-status issues if relevant.\n\n"
        "## Known Divergences From ArkLib\n\n"
        "TODO: record material interface or statement-shape differences.\n\n"
        "## Open Formalization Gaps\n\n"
        "TODO: record important missing theorems, abstractions, or proof gaps.\n\n"
        "## Source Access\n\n"
        f"- Source metadata: [`../sources/{key}/{metadata_name}`](../sources/{key}/{metadata_name})\n"
        "- Public reference: "
        "[`website/blueprint/src/references.bib`](../../../website/blueprint/src/references.bib)\n"
    )


def build_metadata_template(key: str, entry: dict[str, object]) -> str:
    """Build the initial source metadata template."""

    url = canonical_url(entry)
    title = _text_field(entry, "title")
    lines = [
        f"bibkey: {yaml_quote(key)}",
        "source_kind: bibliography-only",
    ]
    if url:
        lines.append(f"canonical_url: {yaml_quote(url)}")
    lines.extend(
        [
            "committed_artifacts: []",
            f"notes: {yaml_quote(f'Scaffolded from references.bib for {title}.')}",
        ]
    )
    return "\n".join(lines) + "\n"


def _refuse_symlink_components(path: Path) -> None:
    """Refuse ``path`` if it or any ancestor below the repo root is a symlink.

    Check from the root down so a link at ``docs/`` or ``docs/kb/`` is
    rejected before inspecting any of its children. A checkout accessed
    through a symlink is legitimate. For paths outside the repository,
    retain the file, parent and grandparent checks.
    """

    chain = [path, *path.parents]
    if REPO_ROOT in chain:
        chain = chain[:chain.index(REPO_ROOT)]
    else:
        chain = chain[:3]
    for component in reversed(chain):
        if component.is_symlink():
            raise FileExistsError(f"Refusing to write through symlink: {path}")


def _existing_spelling(default: Path) -> Path:
    """Use the actual spelling recognized by KB review, including on forced updates."""
    directory = default.parent
    _refuse_symlink_components(directory)
    if default.suffix == ".md":
        if not directory.is_dir():
            return default
        matches = [p for p in directory.iterdir()
                   if p.stem.casefold() == default.stem.casefold()
                   and p.suffix.lower() == ".md"]
        if len(matches) > 1:
            raise FileExistsError(
                f"Ambiguous existing files for {default}: {sorted(matches)}")
        if matches and matches[0].stem != default.stem:
            # `k.md` is not the page for key `K` (KB lint/review match the
            # stem exactly), but scaffolding `K.md` beside it creates two
            # paths that collide on case-insensitive filesystems.  Refuse
            # so the variant is renamed instead of duplicated.
            raise FileExistsError(
                f"Existing page {matches[0]} differs only by case from "
                f"{default}; rename it to {default.name} first")
        return matches[0] if matches else default
    # The per-key source directory has the same hazard: `sources/k/` is
    # not `sources/K/` to KB review, and creating the latter beside it
    # collides on case-insensitive filesystems.
    if directory.parent.is_dir():
        variants = [p for p in directory.parent.iterdir()
                    if p.name.casefold() == directory.name.casefold()
                    and p.name != directory.name]
        if variants:
            raise FileExistsError(
                f"Existing source directory {sorted(variants)[0]} differs "
                f"only by case from {directory}; rename it to "
                f"{directory.name} first")
    if not directory.is_dir():
        return default
    matches = [p for p in directory.iterdir()
               if p.name.lower() in {"metadata.yml", "metadata.yaml"}]
    if len(matches) > 1:
        raise FileExistsError(f"Ambiguous existing files for {default}: {sorted(matches)}")
    return matches[0] if matches else default


def scaffold_paths(key: str) -> tuple[Path, Path]:
    """Return the paper page and metadata paths for ``key``."""

    if not _SAFE_KEY.match(key):
        raise ValueError(f"Unsafe BibTeX key: {key!r}")
    return (
        _existing_spelling(PAPERS_DIR / f"{key}.md"),
        _existing_spelling(SOURCES_DIR / key / "metadata.yml"),
    )


def scaffold_key(key: str, entry: dict[str, object], *, force: bool = False) -> list[Path]:
    """Scaffold missing files for one key and return the paths written."""

    paper_path, metadata_path = scaffold_paths(key)
    written: list[Path] = []

    for path in (paper_path, metadata_path):
        # Check both targets (and their parent directories) before
        # writing either: a regular file squatting on sources/<key>
        # otherwise failed only after the paper stub was written,
        # leaving a half-scaffolded key behind.
        _refuse_symlink_components(path)
        for ancestor in (path.parent, path.parent.parent):
            if ancestor.exists() and not ancestor.is_dir():
                raise FileExistsError(
                    f"Refusing to scaffold through non-directory path: {ancestor}"
                )
        if path.exists() and not path.is_file():
            # A directory (or other non-file) squatting on the path is
            # not an existing page: exists() alone skipped it silently,
            # so the page stayed missing on every rerun while the CLI
            # reported "Already present".
            raise FileExistsError(
                f"Refusing to scaffold over non-file path: {path}"
            )
        if force and path.exists() and path.stat().st_nlink > 1:
            raise FileExistsError(f"Refusing to overwrite a linked file: {path}")
    if force or not paper_path.exists():
        page = build_paper_template(key, entry, metadata_path.name)
        write_if_allowed(paper_path, page, force)
        written.append(paper_path)
    if force or not metadata_path.exists():
        write_if_allowed(metadata_path, build_metadata_template(key, entry), force)
        written.append(metadata_path)

    return written


def scaffold_missing(keys: list[str], entries: dict[str, dict[str, object]]) -> list[Path]:
    """Scaffold missing paper pages or source metadata for ``keys``."""

    written: list[Path] = []
    for key in sorted(keys):
        if key not in entries:
            continue
        if not _SAFE_KEY.match(key):
            # A BibTeX key may contain "/" (e.g. DOI-shaped keys), which
            # cannot become a paper-page filename. Skip it with a warning
            # instead of aborting the whole run partway: keys already
            # written stay written, and every rerun would fail the same
            # way, so no later key would ever scaffold.
            print(
                f"Skipping unsafe BibTeX key {key!r}: "
                "cannot scaffold a paper page for it",
                file=sys.stderr,
            )
            continue
        try:
            written.extend(scaffold_key(key, entries[key]))
        except OSError as error:
            # A symlink squatting on one key's paper/metadata path (or its
            # parent) refuses that key's write, and so does a read-only
            # page or source directory (PermissionError); aborting here
            # would leave every later key unscaffolded on this and every
            # rerun, the same trap the unsafe-key skip above exists to
            # avoid.
            print(f"Skipping BibTeX key {key!r}: {error}", file=sys.stderr)
            continue
    return written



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


class _SingleFlagAction(argparse.Action):
    """Store ``True``, refusing a repeated flag.

    Plain ``store_true`` silently accepts a duplicated flag, so a
    duplicated flag in a scripted invocation is indistinguishable from
    a single deliberate one. The flag names one switch, so a second
    spelling is ambiguous, not an override.
    """

    def __init__(self, option_strings, dest, default=False, required=False,
                 help=None):
        super().__init__(
            option_strings=option_strings, dest=dest, nargs=0,
            const=True, default=default, required=required, help=help,
        )

    def __call__(self, parser, namespace, values, option_string=None):
        seen = getattr(namespace, "_seen_single_flags", None)
        if seen is None:
            seen = set()
            namespace._seen_single_flags = seen
        if self.dest in seen:
            parser.error(f"argument {option_string}: may only be given once")
        seen.add(self.dest)
        setattr(namespace, self.dest, True)


def parse_args() -> argparse.Namespace:
    """Parse CLI arguments."""

    # allow_abbrev=False: --f must not quietly mean --force (the
    # overwrite flag), nor --all mean --all-missing.
    parser = argparse.ArgumentParser(description=__doc__, allow_abbrev=False)
    parser.add_argument("key", nargs="?", help="BibTeX key to scaffold")
    parser.add_argument(
        "--references-json",
        action=_SingleValueAction,
        type=Path,
        default=DEFAULT_REFERENCES_JSON,
        help="Path to the generated references.json file",
    )
    parser.add_argument(
        "--bib",
        action=_SingleValueAction,
        type=Path,
        default=DEFAULT_BIB_PATH,
        help="Fallback path to references.bib if references.json does not exist",
    )
    parser.add_argument(
        "--force",
        action=_SingleFlagAction,
        help="Overwrite existing files instead of refusing to modify them",
    )
    parser.add_argument(
        "--all-missing",
        action=_SingleFlagAction,
        help="Scaffold missing paper/source files for every known BibTeX key",
    )
    args = parser.parse_args()
    if args.all_missing and args.key is not None:
        parser.error("KEY and --all-missing are mutually exclusive")
    if args.all_missing and args.force:
        # Honouring --force here would overwrite every existing paper page
        # with a stub; refusing is safer than silently ignoring the flag.
        parser.error(
            "--force cannot be combined with --all-missing; "
            "use KEY --force to overwrite a single key"
        )
    return args


def write_if_allowed(path: Path, content: str, force: bool) -> None:
    """Write ``content`` to ``path`` unless the file exists and ``force`` is false."""

    # A dangling symlink reports exists() == False, yet write_text would
    # follow it and create the target outside the KB tree. Every ancestor
    # component below the repo root is checked for the same reason (see
    # _refuse_symlink_components).
    _refuse_symlink_components(path)
    if force and path.exists() and path.stat().st_nlink > 1:
        raise FileExistsError(f"Refusing to overwrite a linked file: {path}")
    if path.exists() and not force:
        raise FileExistsError(f"Refusing to overwrite existing file: {path}")
    path.parent.mkdir(parents=True, exist_ok=True)
    path.write_text(content, encoding="utf-8")


def main() -> int:
    """Entry point."""

    args = parse_args()
    try:
        entries = load_entries(args.references_json.resolve(), args.bib.resolve())
    except (OSError, ValueError, RuntimeError) as error:
        # A malformed export (or unreadable bib fallback) is a named
        # refusal, not a traceback -- scaffold_missing already reports
        # per-key failures this way.
        raise SystemExit(str(error)) from error

    if args.all_missing:
        try:
            written = scaffold_missing(sorted(entries), entries)
        except (OSError, ValueError) as error:
            raise SystemExit(str(error)) from error
        if written:
            for path in written:
                print(f"Scaffolded {path.relative_to(REPO_ROOT)}")
        else:
            print("No missing paper pages or source metadata to scaffold.")
        return 0

    if args.key is None:
        raise SystemExit("Provide a BibTeX key or pass --all-missing.")

    key = args.key.strip()
    if key not in entries:
        # BibTeX keys match case-insensitively; resolve a case variant
        # to the canonical spelling instead of rejecting it.
        resolved = resolve_bib_key(key, entries)
        if resolved is None:
            available = ", ".join(sorted(entries)[:10])
            raise SystemExit(f"Unknown BibTeX key {key!r}. Example known keys: {available}")
        key = resolved

    try:
        written = scaffold_key(key, entries[key], force=args.force)
    except (OSError, ValueError) as error:
        # Refusals (symlink/non-file squat, ambiguous spelling, unsafe
        # key) already carry their reason; surface it as the CLI's
        # one-line exit instead of a FileExistsError traceback.
        raise SystemExit(str(error)) from error

    if written:
        for path in written:
            print(f"Scaffolded {path.relative_to(REPO_ROOT)}")
    else:
        paper_path, metadata_path = scaffold_paths(key)
        print(f"Already present: {paper_path.relative_to(REPO_ROOT)}")
        print(f"Already present: {metadata_path.relative_to(REPO_ROOT)}")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
