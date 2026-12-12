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
    to a mention is not part of the filename, so trailing dots and
    hyphens are stripped before lookup. A path-qualified mention
    (`scripts/probes/a/foo.py`) points at that path only: when another
    evidence file shares the basename, counting it as referenced too
    would mask that nothing points at it. A bare filename mention stays
    ambiguous and counts for every file with that name.
    """
    pattern = re.compile(r'[A-Za-z0-9_.-]+')
    targets = set()
    # Path-qualified mentions first; remember their spans so the basename
    # inside one is not re-counted as a bare (ambiguous) mention.
    path_spans = []
    all_paths = [path for paths in by_name.values() for path in paths]
    for match in re.finditer(r'[A-Za-z0-9_./-]+', text):
        mention = match.group(0).rstrip('.-')
        if '/' not in mention:
            continue
        mention = mention.removeprefix('./')
        if mention.rsplit('/', 1)[-1] in by_name:
            # Path-qualified mention of a known basename: it points at
            # one specific path (or nowhere in the evidence set), never
            # at every file sharing the basename.
            path_spans.append(match.span())
        for path in all_paths:
            if path == mention or path.endswith('/' + mention) \
                    or mention.endswith('/' + path):
                targets.add(path)
                path_spans.append(match.span())
    for match in pattern.finditer(text):
        if any(start <= match.start() < end for start, end in path_spans):
            continue
        word = match.group(0)
        # Look up the exact word too, so an evidence file whose own name
        # ends in punctuation is still found.
        for name in {word, word.rstrip('.-')}:
            targets.update(by_name.get(name, []))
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
        if Path(source).suffix not in {'.md', '.lean', '.py', '.json', '.txt', '.yml', '.yaml', '.sh'}:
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
