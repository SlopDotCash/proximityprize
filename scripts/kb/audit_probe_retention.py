#!/usr/bin/env python3
"""Inventory tracked research evidence without executing probes.

Run from a clean snapshot with every tracked file present; working-tree contents
are read directly, so pending deletions must be resolved or audited in a worktree.
"""

from __future__ import annotations

import argparse
import hashlib
import json
import os
import posixpath
import re
import stat
import subprocess
import unicodedata
from collections import defaultdict
from pathlib import Path
from urllib.parse import unquote

REPO_ROOT = Path(__file__).resolve().parents[2]
EVIDENCE_ROOTS = ('scripts/probes/', 'docs/research/sources/',
                  'docs/research/hbk-stepanov-extraction.md')


def is_evidence_path(path: str) -> bool:
    # The last root is one file, not a prefix: a sibling such as
    # hbk-stepanov-extraction.md.bak is not retained evidence.
    return path == EVIDENCE_ROOTS[2] or path.startswith(EVIDENCE_ROOTS[:2])


_TOKEN_CHAR = r"[^\s'\"()\[\]{}<>|`]"
_TOKEN = re.compile(_TOKEN_CHAR + "+")


def _reference_pattern(by_name: dict[str, list[str]]) -> re.Pattern[str]:
    """Keep known path components containing delimiters together during tokenization."""
    unusual = {
        part
        for paths in by_name.values()
        for path in paths
        for part in path.split("/")
        if not _TOKEN.fullmatch(part)
    }
    if not unusual:
        return _TOKEN
    # Prefer a complete component over a token within it (wrap(foo.py)
    # is not a separate mention of foo.py). Preserve the surrounding
    # path so relative links, URL suffixes and ambiguity use one lookup.
    literals = "|".join(re.escape(part) for part in sorted(unusual, key=len, reverse=True))
    return re.compile(rf"(?:{literals}|{_TOKEN_CHAR})+")


def reference_targets(text: str, by_name: dict[str, list[str]], *,
                      pattern: re.Pattern[str] | None = None) -> set[str]:
    """Evidence paths whose filename is mentioned in text.

    A filename mention is a review pointer. Sentence punctuation glued
    to a mention is not part of the filename, so trailing punctuation
    is stripped before lookup. A path-qualified mention
    (`scripts/probes/a/foo.py`) points at that path only: when another
    evidence file shares the basename, counting it as referenced too
    would mask that nothing points at it. A bare filename mention stays
    ambiguous and counts for every file with that name.
    """
    # Evidence filenames may carry Unicode letters or '+' (café.py,
    # probe_a+b.py); an ASCII-only token pattern splits those names and
    # the mention never reaches the by-name lookup. Delimiters are
    # whitespace and the punctuation that wraps a mention in prose,
    # Markdown links, or code spans.
    if pattern is None:
        pattern = _reference_pattern(by_name)
    targets = set()
    for match in pattern.finditer(text):
        token = match.group().removeprefix('./')
        # Look up the exact token too, so a filename that ends in
        # punctuation is still found. Keep each path intact to avoid
        # counting its basename again as a bare mention.
        variants = {token, token.rstrip('.-,;:!?')}
        # Markdown emphasis or strikethrough glued to a mention
        # (`**probe.py**`, `*probe.py*`, `~~probe.py~~`) is wrapping,
        # like the sentence punctuation above: the token pattern keeps
        # `*`/`~`, so the wrapped spelling never reached the by-name
        # lookup and the evidence read as unreferenced. The exact
        # token stays in the set, so a filename that really carries
        # those characters is still found by its own spelling.
        variants |= {v.strip('*~').rstrip('.-,;:!?') for v in list(variants)}
        # Underscore emphasis (`_probe.py_`, `__probe.py__`) wraps a
        # mention the same way, but underscores are also filename
        # characters, so only a balanced run on both ends is wrapping:
        # stripping every underscore would turn a mention of
        # `__init__.py` into a reference to a different `init__.py`.
        variants |= {
            match.group(2).strip('*~').rstrip('.-,;:!?')
            for v in list(variants)
            if (match := re.fullmatch(
                r'(_+)(.+)\1', v.rstrip('.-,;:!?')))
        }
        variants |= {v.replace('\\', '/') for v in list(variants)}
        # A GitHub-style mention may carry a query string
        # (`a/foo.py?plain=1#L7`), and a relative mention may climb
        # with `../` (`../probes/a/foo.py` from a sibling directory):
        # both still point at that evidence file, and missing them
        # reports it as unreferenced.
        variants |= {v.split('?', 1)[0] for v in list(variants)}
        # A Markdown section anchor (`notes.md#section`) likewise
        # points at the file, not at a file named with the anchor.
        variants |= {v.split('#', 1)[0] for v in list(variants)}
        variants |= {re.sub(r'^(?:\.\./|\./)+', '', v) for v in list(variants)}
        # Internal dot segments / doubled slashes
        # (`scripts/probes/a/../a/foo.py`, `scripts/./probes/a/foo.py`)
        # name the same file as the canonical spelling.
        variants |= {posixpath.normpath(v) for v in list(variants)
                     if '/' in v}
        variants |= {re.sub(r'(?::\d+(?:[-:]\d+)?|#L\d+(?:-L?\d+)?)$', '', v)
                     for v in list(variants)}
        # Preserve raw filenames and decode the path after removing URL
        # suffixes so a literal encoded question mark survives.
        decoded = {unquote(v) for v in variants if "%" in v}
        variants |= decoded
        variants |= {posixpath.normpath(v) for v in list(variants)
                     if '/' in v}
        # Decoding can also create the leading climb itself:
        # `%2e%2e/a/foo.py` is `../a/foo.py` once decoded (URL
        # normalization treats a %2e%2e segment as `..`), but the
        # leading-`../` strip above ran on the encoded spelling, so
        # the encoded mention matched nothing while the plain one
        # counted. Strip the climb the decoding produced, keeping
        # the rest of the path so the mention stays path-qualified.
        variants |= {
            re.sub(r'^(?:\.\./|\./)+', '', v)
            for v in decoded
            | {posixpath.normpath(v) for v in decoded if '/' in v}
        }
        variants |= {unicodedata.normalize(form, variant)
                     for variant in list(variants)
                     for form in ('NFC', 'NFD')}
        for mention in variants:
            basename = mention.rsplit('/', 1)[-1]
            for path in by_name.get(basename, []):
                if (path == mention or path.endswith('/' + mention)
                        or mention.endswith('/' + path)):
                    targets.add(path)
    return targets


def inventory() -> dict:
    # Git path names are arbitrary bytes; surrogateescape keeps a non-UTF-8
    # tracked name inventoried under its real name instead of aborting.
    tracked = subprocess.check_output(
        ['git', 'ls-files', '-z'], cwd=REPO_ROOT
    ).decode(errors='surrogateescape').split('\0')
    tracked = sorted(path for path in tracked if path)
    evidence = [path for path in tracked if is_evidence_path(path)]
    by_name = defaultdict(list)
    for path in evidence:
        by_name[Path(path).name].append(path)
    pattern = _reference_pattern(by_name)
    references = defaultdict(set)
    for source in tracked:
        # A reference in NOTES.MD or check.PY is the same reference as in
        # the lowercase spelling; matching the suffix case-sensitively
        # left such sources unscanned and their evidence unreferenced.
        # Text sources beyond the original allowlist (blueprint .tex,
        # lakefile.toml, C/C++, .jsonl, ...) can reference evidence
        # too; scanning only md/lean/py/... reported such evidence
        # unreferenced.
        if Path(source).suffix.lower() not in {
            '.md', '.markdown', '.lean', '.py', '.json', '.jsonl', '.txt',
            '.yml', '.yaml', '.sh', '.tex', '.bib', '.toml', '.cfg', '.rst',
            # The C/C++ and JS/TS families in full: scanning .cpp/.hpp
            # but not .h/.cc, or .tsx but not .jsx, left a reference in
            # a header or JSX source counting for nothing.
            '.c', '.h', '.cpp', '.cc', '.cxx', '.hpp', '.hh', '.hxx',
            '.js', '.mjs', '.cjs', '.jsx', '.ts', '.mts', '.cts', '.tsx',
            '.css', '.html', '.csv', '.patch', '.sty',
            # The tracked PARI/GP probes load one another with
            # read(...); without .gp those references counted for
            # nothing and the loaded probe read as unreferenced.
            '.gp',
        }:
            continue
        if source.startswith('docs/kb/_generated/'):
            continue
        text = (REPO_ROOT / source).read_text(encoding='utf-8', errors='replace')
        for target in reference_targets(text, by_name, pattern=pattern):
            if source != target:
                references[target].add(source)
    records = []
    for path in evidence:
        content = (REPO_ROOT / path).read_bytes()
        records.append({
            'path': path, 'bytes': len(content),
            'sha256': hashlib.sha256(content).hexdigest(),
            'references': sorted(references[path]),
            'disposition': 'retain',
        })
    return {
        'scope': list(EVIDENCE_ROOTS),
        'policy': 'Retain all evidence; direct filename mentions are review pointers only. '
                  'Unreferenced does not mean obsolete. This inventory does not execute or validate claims.',
        'files': len(records), 'bytes': sum(row['bytes'] for row in records),
        'files_with_direct_references': sum(bool(row['references']) for row in records),
        'records': records,
    }


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--output', type=Path, help='Write the full JSON inventory to this local path')
    args = parser.parse_args()
    if args.output:
        # A Lean source outside the evidence roots is a plain, unlinked,
        # regular file, so it passes the checks below and the JSON
        # inventory would replace it. Refuse a .lean output (including
        # through a differently named symlink), like the other kb
        # report writers.
        if '.lean' in (args.output.suffix.casefold(),
                       args.output.resolve().suffix.casefold()):
            raise SystemExit(
                f'Refusing to write inventory over a Lean source: {args.output}')
        # The inventory retains the evidence tree; writing it over a
        # file inside that tree would destroy the evidence it lists.
        # A write through an unrelated hard link would also overwrite
        # the evidence even though resolving symlinks gives another path.
        # Inspect the link itself, including dangling links.
        try:
            output_stat = args.output.lstat()
        except FileNotFoundError:
            output_stat = None
        except OSError as error:
            raise SystemExit(
                f'Cannot inspect inventory output {args.output}: {error}') from error
        else:
            if stat.S_ISLNK(output_stat.st_mode):
                raise SystemExit(f'Refusing symlinked inventory output: {args.output}')
            if not stat.S_ISREG(output_stat.st_mode):
                raise SystemExit(f'Refusing non-regular inventory output: {args.output}')
            if output_stat.st_nlink > 1:
                raise SystemExit(f'Refusing to overwrite a hard-linked file: {args.output}')
        try:
            rel = args.output.resolve().relative_to(REPO_ROOT.resolve()).as_posix()
        except ValueError:
            rel = None
        if rel is not None and (
            is_evidence_path(rel)
            or rel in {root.rstrip('/') for root in EVIDENCE_ROOTS}
        ):
            raise SystemExit(
                f'Refusing to write inventory over retained evidence: {rel}')
        if rel is not None and (REPO_ROOT / '.git').exists():
            tracked = subprocess.run(
                # Literal pathspec magic: `a[1].json` must not glob-match
                # `a1.json`, and `:foo.json` must not parse as magic.
                ['git', 'ls-files', '--error-unmatch', '--',
                 ':(literal)' + rel],
                cwd=REPO_ROOT, capture_output=True, check=False)
            if tracked.returncode == 0:
                raise SystemExit(
                    f'Refusing to write inventory over tracked file: {rel}')
            if tracked.returncode != 1:
                raise SystemExit(
                    'Cannot tell whether inventory output is tracked: '
                    + tracked.stderr.decode(errors='replace').strip())
    result = inventory()
    if args.output:
        try:
            # Like the other kb generators, create the output parent;
            # a directory squatting on the path is a clean refusal,
            # not a traceback after the inventory has run.
            args.output.parent.mkdir(parents=True, exist_ok=True)
            data = json.dumps(result, indent=2) + '\n'
            # The scan can take minutes. Create a new output exclusively,
            # or check the opened file before truncating an existing one.
            if output_stat is None:
                with args.output.open('x', encoding='utf-8') as stream:
                    stream.write(data)
            else:
                flags = os.O_WRONLY | getattr(os, 'O_NOFOLLOW', 0) | getattr(os, 'O_NONBLOCK', 0)
                with os.fdopen(os.open(args.output, flags), 'w', encoding='utf-8') as stream:
                    current = os.fstat(stream.fileno())
                    if current.st_nlink != 1 or not os.path.samestat(output_stat, current):
                        raise SystemExit(f'Refusing changed inventory output: {args.output}')
                    stream.truncate(0)
                    stream.write(data)
        except OSError as error:
            raise SystemExit(
                f'Cannot write inventory to {args.output}: {error}') from error
    print(json.dumps({key: value for key, value in result.items() if key != 'records'}, indent=2))


if __name__ == '__main__':
    main()
