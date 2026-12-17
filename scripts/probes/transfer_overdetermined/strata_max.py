#!/usr/bin/env python3
"""Largest accident prime per stratum in a per-prime penum census.

Strata of an accidental class T = (A, B, C) on Z/n: 'sym' (nontrivial dihedral stabiliser of the
partition), else 'caseII' (sum A = sum B = sum C mod n: equal fibre products, one additive
condition fewer), else 'generic'.  Prints, per stratum, the number of classes by prime and the
largest prime.
Usage: strata_max.py RAWDIR n d
"""
import glob
import os
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, os.path.join(HERE, "..", "transfer_separating_inputs"))
sys.path.insert(0, HERE)
from acc_rank import load_raw, stabilizer  # noqa: E402
from pencil_tools import char0_pencil  # noqa: E402


def main():
    if len(sys.argv) != 4 or sys.argv[1] in ("-h", "--help"):
        sys.exit(__doc__)
    rawdir, n, d = sys.argv[1], int(sys.argv[2]), int(sys.argv[3])
    files = glob.glob(os.path.join(rawdir, "raw_%d_%d_*.txt" % (n, d)))
    ps = sorted(int(f.rsplit("_", 1)[1][:-4]) for f in files)
    res = {}
    done = 0
    for p in ps:
        try:
            cl = load_raw(os.path.join(rawdir, "raw_%d_%d_%d.txt" % (n, d, p)), n)
        except AssertionError:
            continue
        done = max(done, p)
        for T in cl:
            if char0_pencil(*T, n):
                continue
            if stabilizer(T, n) > 1:
                s = "sym"
            elif len({sum(S) % n for S in T}) == 1:
                s = "caseII"
            else:
                s = "generic"
            res.setdefault(s, {}).setdefault(p, 0)
            res[s][p] += 1
    print("(%d,%d) census complete over primes = 1 mod %d up to %d" % (n, d, n, done))
    for s, h in sorted(res.items()):
        print("  %-8s largest %6d   %s" % (s, max(h), " ".join("%d:%d" % kv for kv in sorted(h.items()))))


if __name__ == "__main__":
    main()
