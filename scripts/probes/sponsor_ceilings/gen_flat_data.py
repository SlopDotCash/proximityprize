#!/usr/bin/env python3
"""Exact data for the kernel certificate of the rate-1/2 two-anchor list (|F| < 2^255).

Roles of one depth-2 block (exponent x = omega^c), index k = 2*node + orientation:
  node 0 = P (4c), 1 = C1 (2c), 2 = C2 (128-2c), 3 = G11 (c), 4 = G12 (128-c),
  5 = G21 (64-c), 6 = G22 (64+c);  orientation 1 is the reciprocal partner.
An oriented state is a set S of roles whose node multiplicities x_n satisfy
  x0 + x1 + x3 = x0 + x1 + x4 = x0 + x2 + x5 = x0 + x2 + x6 = 3.
A member chooses one state for each of the 18 blocks (9 sibling pairs (c, 32 - c)) plus the
exponent 192, with total size 129.  The d-triple of a pair (s1, s2) is
  (x1 - x2 of s1, x1 - x2 of s2, x0(s1) - x0(s2)).
The cost of a triple is round(0.75 * log2(m0 / m(t))) with the saddle-point masses (frozen
below as an integer table).  The family is the set of members of total cost <= MBALL.

Outputs (printed): the state mask table, type table, counts N, |D|, K, g, and the digit
certificates used in Lean, all as exact integers.
"""

if __name__ == "__main__":
    import sys as _sys
    if len(_sys.argv) > 1:
        _sys.exit("usage: gen_flat_data.py")

import math
from itertools import product

PATHS = [(0, 1, 3), (0, 1, 4), (0, 2, 5), (0, 2, 6)]


def mults(mask):
    return [((mask >> (2 * n)) & 1) + ((mask >> (2 * n + 1)) & 1) for n in range(7)]


def good(mask):
    x = mults(mask)
    return all(x[a] + x[b] + x[c] == 3 for a, b, c in PATHS)


STATES = [m for m in range(1 << 14) if good(m)]
assert len(STATES) == 272
TYPES = sorted({tuple(mults(m)[:3]) for m in STATES})
assert len(TYPES) == 17


def typ(m):
    return TYPES.index(tuple(mults(m)[:3]))


def size(m):
    return bin(m).count("1")


def odd(m):
    return sum((m >> k) & 1 for k in range(1, 14, 2))


def triple(m1, m2):
    a, b = mults(m1), mults(m2)
    return (a[1] - a[2], b[1] - b[2], a[0] - b[0])


# saddle-point masses per triple (orientation-weighted, size-weighted at u)
pairs = {}
for m1, m2 in product(STATES, STATES):
    t = triple(m1, m2)
    pairs.setdefault(t, {})
    s = size(m1) + size(m2)
    pairs[t][s] = pairs[t].get(s, 0) + 1
U = 1.1015820961548592


def mass(p):
    return sum(w * U ** s for s, w in p.items())


m0 = mass(pairs[(0, 0, 0)])
ALPHA = 0.75
COST = {t: int(round(ALPHA * math.log2(m0 / mass(p)))) for t, p in pairs.items()}
BIG = 99  # cost of a non-occurring triple
MBALL = 4
B = 2 ** 150
L = 256
SIZE = 128  # block part of the size (192 adds one)


def cost_of(t):
    return COST.get(t, BIG)


def main_report():
    print("states", len(STATES), "types", TYPES)
    # cost table indexed by (d1+2, d2+2, delta+2)
    table = [[[cost_of((a - 2, b - 2, c - 2)) for c in range(5)] for b in range(5)] for a in range(5)]
    print("cost table", table)
    # pair generating integer restricted to cost <= MBALL
    Q = 0
    for m1, m2 in product(STATES, STATES):
        c = cost_of(triple(m1, m2))
        if c <= MBALL:
            Q += B ** (size(m1) + size(m2) + L * c)
    Q9 = Q ** 9
    N = sum((Q9 // B ** (SIZE + L * c)) % B for c in range(MBALL + 1))
    print("N =", N, f"2^{math.log2(N):.4f}")
    # triple-vector count: polynomial over realised triples
    B2 = 2 ** 64
    P = sum(B2 ** cost_of(t) for t in pairs if cost_of(t) <= MBALL)
    P9 = P ** 9
    nd = sum((P9 // B2 ** c) % B2 for c in range(MBALL + 1))
    K = 2 * nd
    g = 2 ** 22 // K
    print("|D| =", nd, "K =", K, "g =", g)
    need_list = 256 * (2 ** 127 - 1)
    need_mca = 256 * (2 ** 127 + 2 ** 124)
    print("list ok", N > need_list, "mca ok", N > need_mca, "margin", N / need_mca)
    print("errors", 125 * 2 ** 22 + 1 - g)
    # sanity: every state has even number of odd-exponent roles in lower blocks:
    # G roles are k = 6..13; count chosen G roles
    assert all(sum((m >> k) & 1 for k in range(6, 14)) % 2 == 0 for m in STATES)
    print("masks", STATES)
    print("types of states", [typ(m) for m in STATES])


if __name__ == "__main__":
    main_report()
