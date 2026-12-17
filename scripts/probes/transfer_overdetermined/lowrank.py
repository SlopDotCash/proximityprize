#!/usr/bin/env python3
"""List accidental classes in a penum census whose A-fibre relation lattice has rank <= R for some
fibre, with stabiliser order, fibre exponent sums mod n, affine stabiliser, and the relation basis.
Usage: lowrank.py RAWDIR n d R
"""
import glob
import os
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, os.path.join(HERE, "..", "transfer_separating_inputs"))
sys.path.insert(0, HERE)
from acc_rank import load_raw, stabilizer  # noqa: E402
from pencil_tools import char0_pencil  # noqa: E402
from pog import Dyadic, unit_rank  # noqa: E402


def affine_stab(T, n):
    key = frozenset(frozenset(S) for S in T)
    out = []
    for u in range(1, n, 2):
        for t in range(n):
            img = frozenset(frozenset((u * x + t) % n for x in S) for S in T)
            if img == key:
                out.append((u, t))
    return out


def main():
    if len(sys.argv) != 5 or sys.argv[1] in ("-h", "--help"):
        sys.exit(__doc__)
    rawdir, n, d, R = sys.argv[1], int(sys.argv[2]), int(sys.argv[3]), int(sys.argv[4])
    dy = Dyadic(n)
    for f in sorted(glob.glob(os.path.join(rawdir, "raw_%d_%d_*.txt" % (n, d))),
                    key=lambda s: int(s.rsplit("_", 1)[1][:-4])):
        p = int(f.rsplit("_", 1)[1][:-4])
        try:
            cl = load_raw(f, n)
        except AssertionError:
            continue
        for T in cl:
            if char0_pencil(*T, n):
                continue
            A, B, C = (list(S) for S in T)
            rk = {w: unit_rank(dy, A, B, C, w) for w in "ABC"}
            if min(rk.values()) > R:
                continue
            print("p=%d T=%s ranks=%s stab=%d sums=%s affine_stab=%s"
                  % (p, T, rk, stabilizer(T, n), [sum(S) % n for S in T], affine_stab(T, n)))


if __name__ == "__main__":
    main()
