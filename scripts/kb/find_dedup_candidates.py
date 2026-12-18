#!/usr/bin/env python3
"""Find likely-duplicated declarations across the library.

Consumes the catalog produced by `extract_declarations.py` and surfaces:

* **same-short-name** groups across multiple files / namespaces, ranked
  by how likely the entries are to be unintentional duplicates;
* **near-duplicate docstrings** between distinct declarations in *different*
  files (Jaccard similarity over word sets), useful for spotting "same
  concept, different name" cases.

The output is a markdown report intended for human review when assessing a
PR: regenerate it alongside `declarations.json`, and any new name-collision
or doc-overlap a change introduces shows up directly in the report diff.
It is a *review aid*, not an automatic verdict — eyeball the flagged groups;
most are legitimate (overloaded interfaces, paper-shape vs general form).

Usage::

    uv run --no-project --python 3.12 python ./scripts/kb/find_dedup_candidates.py
    uv run --no-project --python 3.12 python ./scripts/kb/find_dedup_candidates.py \
        --in /tmp/decls.json --out /tmp/dedup.md --doc-threshold 0.9
"""

from __future__ import annotations

import argparse
import json
import math
import re
import unicodedata
from collections import Counter, defaultdict
from urllib.parse import quote
from pathlib import Path

from common import (
    DEFAULT_DECLARATIONS_JSON,
    DEFAULT_DEDUP_REPORT,
    REPO_ROOT,
)

# Defaults shared by the CLI and the freshness check, so a no-argument run
# reproduces the committed report exactly.
DEFAULT_MIN_GROUP = 2
DEFAULT_DOC_THRESHOLD = 0.85
DOC_SIMILARITY_CAP = 80

# Short names so common they'd dominate the report without telling us
# anything. (Conservative blacklist; expand on demand.)
TRIVIAL_NAMES = frozenset({
    "mk", "rec", "noConfusion", "casesOn", "recOn", "ext", "intro",
    "elim", "id", "comp", "default", "instance", "cast",
    "add", "sub", "mul", "div", "neg", "one", "zero", "inv",
    "le", "lt", "ge", "gt", "eq", "ne",
    "and", "or", "not", "iff", "imp",
    "succ", "pred", "min", "max",
    "of", "from", "to", "coe", "val",
    "true", "false",
    # Mathlib-bridge metanames that occur all over.
    "isUnit", "isEmpty", "isSubsingleton", "isFinite",
})

# Unicode letters, not just ASCII: a Greek/accented docstring yielded no
# words at all, so near-duplicate detection was blind to it.
DOC_WORD_RE = re.compile(r"[^\W\d_][\w-]+")


def _doc_words(doc: str) -> set[str]:
    normalized = (
        unicodedata.normalize("NFC", doc)
        .casefold()
        .replace("-", " ")
        .replace("_", " ")
    )
    return {w for w in DOC_WORD_RE.findall(normalized) if len(w) >= 4}


def _file_link(fpath: str, line: object) -> str:
    """Markdown link to a declaration site, URL-quoting the path.

    A path containing a space or `)` otherwise breaks the link
    destination, so the report bullet points nowhere (or at the
    wrong target) for exactly the files a reviewer needs to open.
    """

    # The link text needs its own escaping: a `]` in the path would
    # end the text early however well-quoted the destination is.
    # A line break in the path (the destination is already
    # percent-quoted) would split the report bullet across lines.
    text = (fpath.replace("\\", "\\\\").replace("[", "\\[")
            .replace("]", "\\]").replace("\r", "\\r").replace("\n", "\\n"))
    return f"[{text}:{line}](../../../{quote(fpath, safe='/')}#L{line})"


def _code_span(text: str) -> str:
    """A Markdown code span for ``text``, however many backticks it holds.

    A quoted Lean name may contain a backtick (``«foo`bar»``); wrapping
    it in single backticks broke out of the span. The fence is one
    backtick longer than the longest run inside, per CommonMark.
    """
    # A quoted Lean name may contain a line break (``«foo\nbar»``);
    # left literal it splits the heading or bullet it sits in, so
    # spell it out. Every other character is shown as-is.
    text = text.replace("\r", "\\r").replace("\n", "\\n")
    longest = max((len(run) for run in re.findall(r"`+", text)), default=0)
    fence = "`" * (longest + 1)
    pad = " " if (text.startswith("`") or text.endswith("`")
                  or (text.startswith(" ") and text.endswith(" ")
                      and text.strip())) else ""
    return f"{fence}{pad}{text}{pad}{fence}"


def _doc_excerpt(doc: str) -> str:
    """One-line excerpt of a docstring for a report bullet.

    Docstrings are normally multi-line; embedding the raw first 100
    chars breaks the bullet across lines, so the continuation reads as
    stray report text (and can inject headings/list items of its own).
    Collapse whitespace first, then truncate. Markdown-significant
    characters are escaped: the excerpt is quoted text, so a
    docstring containing `[click](url)` or `**bold**` must not
    render as a live link or emphasis in the generated report.
    """
    excerpt = " ".join(doc.split())[:100].rstrip()
    return re.sub(r"([\\`*_\[\]<>|~])", r"\\\1", excerpt)


def _jaccard(a: set[str], b: set[str]) -> float:
    if not a or not b:
        return 0.0
    common = len(a & b)
    return common / (len(a) + len(b) - common)


def collect_groups(data: dict) -> dict[str, list[dict]]:
    """Bucket declarations by short_name."""
    groups: dict[str, list[dict]] = defaultdict(list)
    for fpath, entry in data["files"].items():
        for d in entry["declarations"]:
            short = d.get("short_name") or ""
            if not short or short.startswith("_anon_"):
                continue
            d2 = dict(d)
            d2["file"] = fpath
            groups[short].append(d2)
    return groups


def _interestingness(group: list[dict]) -> int:
    """Heuristic ranking: bigger = more likely worth a look."""
    files = {d["file"] for d in group}
    namespaces = {d["namespace"] for d in group}
    n_files = len(files)
    n_ns = len(namespaces)
    # Cross-file is more interesting than within-file (within-file is
    # usually overloaded notation / typeclass instances of distinct kinds).
    return n_files * 10 + n_ns


def render_short_name_report(groups: dict[str, list[dict]], min_group: int) -> list[str]:
    lines: list[str] = []
    candidates = []
    for short, ds in groups.items():
        if short in TRIVIAL_NAMES or len(short) <= 2:
            continue
        if len(ds) < min_group:
            continue
        # Skip groups where everything is in the same file (likely
        # intentional overloads / typeclass instances).
        if len({d["file"] for d in ds}) <= 1:
            continue
        candidates.append((short, ds))
    candidates.sort(key=lambda kv: (-_interestingness(kv[1]), kv[0]))

    lines.append(f"## Same short-name across multiple files ({len(candidates)} groups)")
    lines.append("")
    lines.append(
        "Each group lists declarations sharing a short name across "
        "≥2 files. Most are legitimate (overloaded interface, paper-"
        "shape vs general form), but the list is the right anchor to "
        "look for duplicates."
    )
    lines.append("")
    for short, ds in candidates:
        lines.append(f"### {_code_span(short)} ({len(ds)} declarations, "
                     f"{len({d['file'] for d in ds})} files)")
        lines.append("")
        for d in sorted(ds, key=lambda x: (x["file"], x["line"])):
            doc = _doc_excerpt(d["doc"])
            lines.append(
                f"- {_code_span(d['kind'] + ' ' + d['name'])} "
                f"{_file_link(d['file'], d['line'])} "
                f"— {doc or '(no docstring)'}"
            )
        lines.append("")
    return lines


def check_doc_threshold(threshold: float) -> float:
    """Return ``threshold`` if it is a finite Jaccard threshold in (0, 1].

    The prefix-filter bucketing is exact only in that range; a threshold
    of 0 or below would require comparing every pair (including disjoint
    docstrings), and ``nan``/``inf`` cannot size a prefix.
    """
    if not (math.isfinite(threshold) and 0 < threshold <= 1):
        raise ValueError(
            f"doc threshold must be a finite number in (0, 1], got `{threshold}`")
    return threshold


def _doc_threshold_arg(text: str) -> float:
    """Argparse type for ``--doc-threshold``."""
    try:
        return check_doc_threshold(float(text))
    except ValueError as err:
        raise argparse.ArgumentTypeError(str(err)) from err


def render_doc_similarity_report(data: dict, threshold: float) -> list[str]:
    """Pairs of cross-file declarations with high docstring Jaccard similarity."""
    check_doc_threshold(threshold)
    decls: list[dict] = []
    for fpath, entry in data["files"].items():
        for d in entry["declarations"]:
            short = d.get("short_name") or ""
            if not short or short.startswith("_anon_"):
                continue
            words = _doc_words(d["doc"])
            if len(words) < 5:
                continue
            d2 = dict(d)
            d2["file"] = fpath
            d2["_words"] = words
            decls.append(d2)

    # Bucket by word-prefix to avoid the n^2 explosion across the whole
    # library. Anchoring only on the three longest words silently missed
    # pairs whose longest words differ: two 95-word docstrings sharing
    # 92 words (Jaccard 0.94) were never compared. Prefix filtering is
    # exact instead: order words globally (rarest first, so buckets stay
    # small) and anchor each decl on its first
    # ``n - ceil(threshold * n) + 1`` words -- Jaccard >= threshold
    # implies an overlap of at least ``threshold * n`` words, which
    # forces those prefixes to intersect.
    frequencies = Counter(word for d in decls for word in d["_words"])
    buckets: dict[str, list[dict]] = defaultdict(list)
    for d in decls:
        ordered = sorted(d["_words"], key=lambda w: (frequencies[w], w))
        prefix = len(ordered) - math.ceil(
            threshold * len(ordered) - 1e-9) + 1
        anchors = ordered[:max(1, prefix)]
        for a in anchors:
            buckets[a].append(d)

    seen_pairs: set[tuple] = set()
    hits: list[tuple[float, dict, dict]] = []
    for bucket in buckets.values():
        if len(bucket) < 2:
            continue
        # No bucket-size cap: a bucket over 40 is exactly the copy-paste
        # cluster this report exists to surface (41 identical docstrings
        # used to report 0 pairs). The size-ratio filter below keeps the
        # pairwise scan cheap: Jaccard >= threshold implies
        # min(|a|, |b|) / max(|a|, |b|) >= threshold.
        for i, a in enumerate(bucket):
            for b in bucket[i + 1:]:
                # Cross-file only: same-file collisions are usually
                # overloads, and cross-file dups are the point of the report.
                # The same fully-qualified name in two files is exactly such
                # a duplicate, so it is compared like any other pair; pairs
                # are keyed by declaration site, not by name alone.
                if a["file"] == b["file"]:
                    continue
                small, large = sorted((len(a["_words"]), len(b["_words"])))
                if small / large < threshold:
                    continue
                score = _jaccard(a["_words"], b["_words"])
                if not score >= threshold:
                    continue
                # A pair can share several anchors. Remember only matches:
                # common anchors generate millions of rejected pairs.
                key = tuple(sorted([
                    (a["file"], a["line"], a["name"]),
                    (b["file"], b["line"], b["name"]),
                ]))
                if key not in seen_pairs:
                    seen_pairs.add(key)
                    hits.append((score, a, b))
    hits.sort(key=lambda h: (-h[0], h[1]["name"], h[2]["name"]))

    lines: list[str] = []
    lines.append(f"## Near-duplicate docstrings (Jaccard ≥ {threshold:.2f}, "
                 f"{len(hits)} cross-file pairs)")
    lines.append("")
    lines.append(
        "Each pair has docstrings sharing a high fraction of (4+-letter) "
        "words, in different files. Most are unrelated coincidences in "
        "boilerplate; look for pairs where the *concept* matches."
    )
    if len(hits) > DOC_SIMILARITY_CAP:
        lines.append(
            f"Showing the first {DOC_SIMILARITY_CAP} of {len(hits)} pairs; "
            "the rest are omitted from this report."
        )
    lines.append("")
    for s, a, b in hits[:DOC_SIMILARITY_CAP]:
        lines.append(
            f"- **{s:.2f}** {_code_span(a['name'])} "
            f"{_file_link(a['file'], a['line'])} "
            f"vs {_code_span(b['name'])} "
            f"{_file_link(b['file'], b['line'])}"
        )
        lines.append(f"    - a: {_doc_excerpt(a['doc'])}")
        lines.append(f"    - b: {_doc_excerpt(b['doc'])}")
    lines.append("")
    return lines


def render_stats(data: dict) -> list[str]:
    lines = ["## Stats", ""]
    for root, s in data["stats"].items():
        lines.append(f"- {_code_span(root)} — {s['files']} files, {s['declarations']} declarations")
    lines.append("")
    return lines



def _validate_catalog(data: object) -> None:
    """Reject a malformed declaration catalog with a named error.

    Indexing straight into the payload crashed with a bare
    ``KeyError``/``AttributeError`` on a truncated or wrong-shaped
    catalog, naming neither the problem nor the remedy.
    """
    def fail(problem: str) -> None:
        raise ValueError(
            f"malformed declaration catalog: {problem}; "
            "regenerate it with extract_declarations.py")

    def check_text(value: str, where: str) -> None:
        try:
            value.encode("utf-8")
        except UnicodeEncodeError:
            fail(f"{where} is not valid UTF-8 text")

    if not isinstance(data, dict):
        fail("top level is not a JSON object")
    files = data.get("files")
    stats = data.get("stats")
    if not isinstance(files, dict):
        fail("missing `files` object")
    if not isinstance(stats, dict):
        fail("missing `stats` object")
    for root, root_stats in stats.items():
        check_text(root, f"stats root {root!r}")
        if not isinstance(root_stats, dict) or not all(
            isinstance(root_stats.get(field), int)
            and not isinstance(root_stats.get(field), bool)
            and root_stats.get(field) >= 0
            for field in ("files", "declarations")
        ):
            fail(f"stats for {root!r} lack file/declaration counts")
    for fpath, entry in files.items():
        check_text(fpath, f"file path {fpath!r}")
        if not isinstance(entry, dict) or not isinstance(
            entry.get("declarations"), list
        ):
            fail(f"{fpath!r} lacks a `declarations` list")
        for decl in entry["declarations"]:
            if not isinstance(decl, dict) or not all(
                isinstance(decl.get(field), str)
                for field in ("short_name", "name", "kind", "namespace", "doc")
            ) or not isinstance(decl.get("line"), int) or isinstance(
                decl.get("line"), bool
            ) or decl.get("line") < 1:
                fail(f"declaration in {fpath!r} lacks catalog fields")
            for field in ("short_name", "name", "kind", "namespace", "doc"):
                check_text(decl[field], f"declaration {field} in {fpath!r}")

def build_report(
    data: dict,
    *,
    min_group: int = DEFAULT_MIN_GROUP,
    doc_threshold: float = DEFAULT_DOC_THRESHOLD,
) -> str:
    """Render the full dedup-candidate markdown report for a catalog payload.

    Deterministic given ``data`` (which is itself deterministic), so it is
    safe to freshness-check the committed report against a fresh extraction.
    """
    _validate_catalog(data)
    check_doc_threshold(doc_threshold)
    if min_group < 1:
        raise ValueError(f"min_group must be at least 1, got {min_group!r}")
    groups = collect_groups(data)
    lines: list[str] = []
    lines.append("# ArkLib dedup-candidate report")
    lines.append("")
    lines.append(
        "Generated from `docs/kb/_generated/declarations.json`. "
        "**Eyeball, do not auto-rewrite.** The point is to surface "
        "name collisions and doc-string overlap that *might* indicate "
        "an opportunity to consolidate."
    )
    lines.append("")
    lines.extend(render_stats(data))
    lines.extend(render_short_name_report(groups, min_group))
    lines.extend(render_doc_similarity_report(data, doc_threshold))
    return "\n".join(lines)


class _SingleValueAction(argparse.Action):
    """Store one value, refusing a repeated scalar option.

    Plain ``store`` is last-wins, so ``--out report.md --out other.md``
    silently wrote the report to the second path and dropped the first,
    and a repeated ``--in``/``--min-group``/``--doc-threshold`` likewise
    re-aimed the report at a different catalog or threshold. Each option
    names one value, so a second spelling is ambiguous, not an override.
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


def _min_group_arg(value: str) -> int:
    min_group = int(value)
    if min_group < 1:
        raise argparse.ArgumentTypeError(
            f"min group must be at least 1, got {value!r}")
    return min_group


def parse_args() -> argparse.Namespace:
    """Parse CLI arguments."""
    p = argparse.ArgumentParser(
        description=__doc__.split("\n\n")[0], allow_abbrev=False)
    p.add_argument("--in", dest="inp", action=_SingleValueAction, type=Path, default=DEFAULT_DECLARATIONS_JSON,
                   help="Catalog JSON from extract_declarations.py "
                        "(default: docs/kb/_generated/declarations.json)")
    p.add_argument("--out", action=_SingleValueAction, type=Path, default=DEFAULT_DEDUP_REPORT,
                   help="Markdown report path "
                        "(default: docs/kb/_generated/dedup-report.md)")
    p.add_argument("--min-group", action=_SingleValueAction, type=_min_group_arg, default=DEFAULT_MIN_GROUP,
                   help=f"Minimum group size to report (default {DEFAULT_MIN_GROUP})")
    p.add_argument("--doc-threshold", action=_SingleValueAction, type=_doc_threshold_arg, default=DEFAULT_DOC_THRESHOLD,
                   help="Jaccard similarity threshold in (0, 1] "
                        f"(default {DEFAULT_DOC_THRESHOLD})")
    return p.parse_args()


def display_path(path: Path) -> Path:
    """Path relative to the repository when possible, else as given."""
    try:
        return path.relative_to(REPO_ROOT)
    except ValueError:
        return path


def main() -> int:
    """Entry point."""
    args = parse_args()
    inp = args.inp if args.inp.is_absolute() else REPO_ROOT / args.inp
    out = args.out if args.out.is_absolute() else REPO_ROOT / args.out
    try:
        target = out.resolve()
        same = inp.resolve() == target or (inp.is_file() and out.is_file() and inp.samefile(out))
        if out.is_symlink() or (out.exists() and (
                not out.is_file() or out.stat().st_nlink > 1)):
            raise SystemExit(f"Refusing to write dedup report to a linked or non-file path: {out}")
        if target.suffix.casefold() == ".lean" or target.is_relative_to(REPO_ROOT / "ArkLib"):
            raise SystemExit(f"Refusing to write dedup report over Lean sources: {out}")
    except (OSError, RuntimeError) as error:
        raise SystemExit(f"Cannot check dedup paths {inp}, {out}: {error}") from error
    if same:
        # Writing the markdown report over the catalog it was built from
        # destroys the input; the next run then fails on invalid JSON.
        raise SystemExit(f"Refusing to write dedup report over its input: {inp}")
    try:
        data = json.loads(inp.read_text(encoding="utf-8"))
        report = build_report(data, min_group=args.min_group, doc_threshold=args.doc_threshold)
    except (OSError, ValueError, RecursionError) as error:
        raise SystemExit(f"Invalid declaration catalog {inp}: {error}") from error
    try:
        out.parent.mkdir(parents=True, exist_ok=True)
        out.write_text(report + "\n", encoding="utf-8")
    except OSError as error:
        # An existing directory as --out (or a regular file squatting
        # on a parent component) is a named refusal, not a traceback
        # after the report has been built.
        raise SystemExit(f"Cannot write dedup report to {out}: {error}") from error
    print(f"Wrote {display_path(out)}")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
