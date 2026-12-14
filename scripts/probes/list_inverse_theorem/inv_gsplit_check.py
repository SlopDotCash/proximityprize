#!/usr/bin/env python3
"""Check on the census records (top 40 per cell): is every centre with d_1 below the generic stratum
floor((N+1)/2) G-split?  (Finding 5 of Section 2, item 1 of Conjecture IC.)"""

import argparse as _argparse

if __name__ == "__main__":
    _argparse.ArgumentParser(
        allow_abbrev=False,
        description="Check whether every below-generic centre in the census records is G-split.",
        epilog="Run without arguments from the directory containing the inv_census_n*_k*_r*.jsonl files.",
    ).parse_args()

import json, glob, re
for fn in sorted(glob.glob("inv_census_n*_k*_r*.jsonl")):
    n, k, r = map(int, re.findall(r"n(\d+)_k(\d+)_r(\d+)", fn)[0])
    N = n - k; gen = (N + 1) // 2
    recs = [json.loads(l) for l in open(fn)]
    below = [x for x in recs if x['apolar']['d1'] < gen]
    bad = [x for x in below if not x['apolar']['G_split']]
    Ls = [x['L'] for x in below]
    print(f"n={n} k={k} r={r}: {len(recs)} records, generic d1={gen}; below generic: {len(below)}"
          f" (L {min(Ls) if Ls else '-'}..{max(Ls) if Ls else '-'}); non-G-split among them: {len(bad)}")
