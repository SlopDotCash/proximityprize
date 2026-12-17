#!/usr/bin/env python3
"""Relation-lattice ranks of accidental split pencils found by penum.

For a triple T = (A, B, C) of disjoint d-subsets of Z/n and a fibre X in T, let R_X be the ratio of
the locators of the other two fibres.  Write R_X(x) = zeta^t * prod_r eps_r^{E_r(x)} with
eps_r = 1 - zeta^r, r odd in [1, n/2) (these are multiplicatively independent modulo torsion), and
let r_X(T) be the rank of the lattice spanned by E(x) - E(x0), x in X.  r_X is the number of
independent characteristic-0 multiplicative conditions that "R_X constant on X mod P" imposes.
A characteristic-0 pencil has r_X = 0 for all X.

Usage: acc_rank.py RAWDIR n d   (reads RAWDIR/raw_<n>_<d>_<p>.txt for all p present)
Prints, per prime: number of accidental classes and the multiset of (r_min, r_A, r_B, r_C, rank, stab).
"""
import glob
import os
import sys
from collections import Counter

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, os.path.join(HERE, "..", "transfer_separating_inputs"))
sys.path.insert(0, HERE)
from pog import Dyadic, unit_rank  # noqa: E402
from pencil_tools import mask_to_set, canon_triple, char0_pencil  # noqa: E402


def load_raw(path, n):
    lines = open(path).read().strip().split("\n")
    assert lines[-1].startswith("# done"), path
    found = set()
    for ln in lines:
        if ln.startswith("#") or not ln.strip():
            continue
        a, b, c = (int(x, 16) for x in ln.split())
        found.add(canon_triple((mask_to_set(a, n), mask_to_set(b, n), mask_to_set(c, n)), n))
    return found


def stabilizer(T, n):
    key = frozenset(frozenset(S) for S in T)
    cnt = 0
    for s in range(n):
        for sign in (1, -1):
            img = frozenset(frozenset((sign * x + s) % n for x in S) for S in T)
            if img == key:
                cnt += 1
    return cnt


def ranks(dy, T):
    A, B, C = (list(S) for S in T)
    rA = unit_rank(dy, A, B, C, "A")
    rB = unit_rank(dy, A, B, C, "B")
    rC = unit_rank(dy, A, B, C, "C")
    rT = unit_rank(dy, A, B, C, "ABC")
    return rA, rB, rC, rT


def main():
    if len(sys.argv) != 4 or sys.argv[1] in ("-h", "--help"):
        sys.exit(__doc__)
    rawdir, n, d = sys.argv[1], int(sys.argv[2]), int(sys.argv[3])
    dy = Dyadic(n)
    files = glob.glob(os.path.join(rawdir, "raw_%d_%d_*.txt" % (n, d)))
    ps = sorted(int(f.rsplit("_", 1)[1][:-4]) for f in files)
    tot = Counter()
    for p in ps:
        f = os.path.join(rawdir, "raw_%d_%d_%d.txt" % (n, d, p))
        try:
            cl = load_raw(f, n)
        except AssertionError:
            continue
        acc = [T for T in cl if not char0_pencil(*T, n)]
        stats = Counter()
        for T in acc:
            rA, rB, rC, rT = ranks(dy, T)
            st = stabilizer(T, n)
            stats[(min(rA, rB, rC), tuple(sorted((rA, rB, rC))), rT, st)] += 1
            tot[(min(rA, rB, rC), st)] += 1
        print("p=%d classes=%d accidents=%d  %s" % (p, len(cl), len(acc),
              " ".join("%s:%d" % (k, v) for k, v in sorted(stats.items()))))
    print("TOTAL (r_min, stab): %s" % sorted(tot.items()))


if __name__ == "__main__":
    main()
