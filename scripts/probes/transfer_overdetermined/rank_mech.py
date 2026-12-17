#!/usr/bin/env python3
"""Explain rank deficiencies of accident relation lattices.

For an accidental class T and fibre X, let m_X be the number of distinct characteristic-0 values
of R_X on X (exact: equal exponent vector and torsion) and r_X the rank of the relation lattice
(span of E(x) - E(x0)).  Always r_X <= m_X - 1.  Classify T by its fibre of least r_X:
  'full'     r = d - 1 (no deficiency)
  'coinc'    r = m - 1 < d - 1: the deficiency is exactly the value coincidences (near-pencil type)
  'multdep'  r < m - 1: a multiplicative dependency among distinct values
and record the dihedral stabiliser (1 or more).  Prints counts per prime and the largest prime of
each kind.
Usage: rank_mech.py RAWDIR n d
"""
import glob
import os
import sys
from collections import defaultdict

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, os.path.join(HERE, "..", "transfer_separating_inputs"))
sys.path.insert(0, HERE)
from acc_rank import load_raw, stabilizer  # noqa: E402
from pencil_tools import char0_pencil  # noqa: E402
from pog import Dyadic, smith_diagonal  # noqa: E402


def fibre_data(dy, test, num, den):
    vals = [dy.ratio_value(x, list(num), list(den)) for x in test]
    m = len({(tuple(E), T) for E, T in vals})
    E0 = vals[0][0]
    rows = [[a - b for a, b in zip(E, E0)] for E, _ in vals[1:]]
    r = len(smith_diagonal(rows, dy.m)) if any(any(r) for r in rows) else 0
    return r, m


def main():
    if len(sys.argv) != 4 or sys.argv[1] in ("-h", "--help"):
        sys.exit(__doc__)
    rawdir, n, d = sys.argv[1], int(sys.argv[2]), int(sys.argv[3])
    dy = Dyadic(n)
    files = glob.glob(os.path.join(rawdir, "raw_%d_%d_*.txt" % (n, d)))
    ps = sorted(int(f.rsplit("_", 1)[1][:-4]) for f in files)
    res = defaultdict(lambda: defaultdict(int))
    for p in ps:
        try:
            cl = load_raw(os.path.join(rawdir, "raw_%d_%d_%d.txt" % (n, d, p)), n)
        except AssertionError:
            continue
        for T in cl:
            if char0_pencil(*T, n):
                continue
            A, B, C = T
            best = min(fibre_data(dy, A, C, B), fibre_data(dy, B, C, A), fibre_data(dy, C, A, B))
            r, m = best
            kind = "full" if r == d - 1 else ("coinc" if r == m - 1 else "multdep")
            st = "sym" if stabilizer(T, n) > 1 else "nosym"
            res[(kind, st)][p] += 1
    for k in sorted(res):
        h = res[k]
        print("%-8s %-5s total %6d largest %6d   %s" % (k[0], k[1], sum(h.values()), max(h),
              " ".join("%d:%d" % kv for kv in sorted(h.items())[:12])))


if __name__ == "__main__":
    main()
