#!/usr/bin/env python3
"""Summarise census jsonl files: per cell, the best list sizes found and the apolar type of each."""

import argparse as _argparse

if __name__ == "__main__":
    _argparse.ArgumentParser(
        allow_abbrev=False,
        description="Summarise census jsonl files: per cell, the best list sizes and apolar types.",
        epilog="Run without arguments from the directory containing the inv_census_n*_k*_r*.jsonl files.",
    ).parse_args()

import json, glob, re
import sys as _sys
from collections import defaultdict
_files = sorted(glob.glob("inv_census_n*_k*_r*.jsonl"))
if not _files:
    _sys.exit("usage: inv_census_summary.py (run from the directory containing the inv_census_n*_k*_r*.jsonl files)")
rows = []
for fn in _files:
    n, k, r = map(int, re.findall(r"n(\d+)_k(\d+)_r(\d+)", fn)[0])
    recs = [json.loads(l) for l in open(fn)]
    if not recs: continue
    best = recs[0]['L']
    # structured (G-split) best and non-G-split best
    gs = [x for x in recs if x['apolar']['G_split']]
    ng = [x for x in recs if not x['apolar']['G_split']]
    def fmt(x):
        if x is None: return "-"
        a = x['apolar']
        return f"{x['L']} (d1={a['d1']}, b={a['b']}, mult0={a['mult0']}, multinf={a['multinf']}, G-roots={len(a['G_roots'])}, {x['label']})"
    rows.append((n, k, r, best, fmt(gs[0] if gs else None), fmt(ng[0] if ng else None)))
if not rows:
    _sys.exit("usage: inv_census_summary.py (the inv_census_n*_k*_r*.jsonl files contain no records)")
for n, k, r, best, g, ng in rows:
    print(f"n={n} k={k} r={r}: best {best}\n    best G-split: {g}\n    best non-G-split: {ng}")
