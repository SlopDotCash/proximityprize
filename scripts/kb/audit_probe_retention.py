#!/usr/bin/env python3
"""Inventory tracked research evidence without executing probes.

Run from a clean snapshot with every tracked file present; working-tree contents
are read directly, so pending deletions must be resolved or audited in a worktree.
"""

from __future__ import annotations

import argparse
import hashlib
import json
import re
import subprocess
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


def reference_targets(text: str, by_name: dict[str, list[str]]) -> set[str]:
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
    pattern = re.compile(r"[^\s\\'\"()\[\]{}<>|`]+")
    targets = set()
    for match in pattern.finditer(text):
        token = match.group().removeprefix('./')
        # Look up the exact token too, so a filename that ends in
        # punctuation is still found. Keep each path intact to avoid
        # counting its basename again as a bare mention.
        variants = {token, token.rstrip('.-,;:!?')}
        # A GitHub-style mention may carry a query string
        # (`a/foo.py?plain=1#L7`), and a relative mention may climb
        # with `../` (`../probes/a/foo.py` from a sibling directory):
        # both still point at that evidence file, and missing them
        # reports it as unreferenced.
        variants |= {v.split('?', 1)[0] for v in list(variants)}
        variants |= {re.sub(r'^(?:\.\./|\./)+', '', v) for v in list(variants)}
        variants |= {re.sub(r'(?::\d+(?:[-:]\d+)?|#L\d+(?:-L?\d+)?)$', '', v)
                     for v in list(variants)}
        # Preserve raw filenames and decode the path after removing URL
        # suffixes so a literal encoded question mark survives.
        variants |= {unquote(v) for v in variants if "%" in v}
        for mention in variants:
            basename = mention.rsplit('/', 1)[-1]
            for path in by_name.get(basename, []):
                if (path == mention or path.endswith('/' + mention)
                        or mention.endswith('/' + path)):
                    targets.add(path)
    # A path whose components carry a tokenizer delimiter (`foo(1).py`,
    # `foo[1]/bar.py`) is split before it can reach the lookup above, so
    # search for its spellings directly. A spelling counts only at a
    # mention boundary: not preceded by a path/name character (that
    # would make it the tail of a longer, different path -- which is
    # also what keeps a path-qualified mention from counting as a bare
    # one for a same-named file elsewhere) and not followed by a name
    # character (a longer filename such as `foo(1).py.bak`).
    decoded = unquote(text)
    for paths in by_name.values():
        for path in paths:
            if not any(char in path for char in "()[]{}<>'\"`|\\"):
                continue
            parts = path.split('/')
            spellings = {'/'.join(parts[i:]) for i in range(len(parts))}
            spellings |= {prefix + s for s in list(spellings)
                          for prefix in ('../', './')}
            for spelling in spellings:
                for match in re.finditer(re.escape(spelling), decoded):
                    before = decoded[match.start() - 1] if match.start() else ''
                    after = decoded[match.end():match.end() + 1]
                    if before and (before.isalnum() or before in '_./-'):
                        continue
                    if after and (after.isalnum() or after in '_-'):
                        continue
                    if after == '.' and decoded[match.end() + 1:match.end() + 2].isalnum():
                        continue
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
    references = defaultdict(set)
    for source in tracked:
        # A reference in NOTES.MD or check.PY is the same reference as in
        # the lowercase spelling; matching the suffix case-sensitively
        # left such sources unscanned and their evidence unreferenced.
        if Path(source).suffix.lower() not in {'.md', '.lean', '.py', '.json', '.txt', '.yml', '.yaml', '.sh'}:
            continue
        if source.startswith('docs/kb/_generated/'):
            continue
        text = (REPO_ROOT / source).read_text(encoding='utf-8', errors='replace')
        for target in reference_targets(text, by_name):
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
    result = inventory()
    if args.output:
        args.output.write_text(json.dumps(result, indent=2) + '\n', encoding='utf-8')
    print(json.dumps({key: value for key, value in result.items() if key != 'records'}, indent=2))


if __name__ == '__main__':
    main()
