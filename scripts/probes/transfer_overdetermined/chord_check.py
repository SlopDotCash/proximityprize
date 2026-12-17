#!/usr/bin/env python3
"""Check corollary 2 of the line lemma on census accidents: inside one parity class q of a fibre,
all pairs {a, b} with R(a) = R(b) in characteristic 0 have the same a + b mod n, unless both
other fibres are invariant under i -> i + n/2 on the class 1 - q.
Usage: chord_check.py RAWFILE n
"""
import os
import sys
from itertools import combinations

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, os.path.join(HERE, "..", "transfer_separating_inputs"))
sys.path.insert(0, HERE)
from acc_rank import load_raw  # noqa: E402
from pencil_tools import char0_pencil  # noqa: E402
from pog import Dyadic  # noqa: E402


def anti_inv(S, n, par):
    s = set(S)
    return all(((x + n // 2) % n in s) for x in S if x % 2 == par)


def main():
    if len(sys.argv) != 3 or sys.argv[1] in ("-h", "--help"):
        sys.exit(__doc__)
    f, n = sys.argv[1], int(sys.argv[2])
    dy = Dyadic(n)
    tested = viol = 0
    for T in load_raw(f, n):
        if char0_pencil(*T, n):
            continue
        A, B, C = T
        for test, num, den in ((A, C, B), (B, C, A), (C, A, B)):
            for q in (0, 1):
                X = [x for x in test if x % 2 == q]
                val = {x: tuple(dy.ratio_value(x, list(num), list(den))[0]) + (dy.ratio_value(x, list(num), list(den))[1],) for x in X}
                pairs = [(a, b) for a, b in combinations(X, 2) if val[a] == val[b]]
                if len(pairs) < 2:
                    continue
                if anti_inv(num, n, 1 - q) and anti_inv(den, n, 1 - q):
                    continue
                tested += 1
                if len({(a + b) % n for a, b in pairs}) > 1:
                    viol += 1
                    print("VIOLATION", T, test, q, pairs)
    print("%s: parity classes with >= 2 coincidence pairs and no antipodal invariance: %d; violations: %d"
          % (os.path.basename(f), tested, viol))


if __name__ == "__main__":
    main()
