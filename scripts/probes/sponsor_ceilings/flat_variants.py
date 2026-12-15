#!/usr/bin/env python3
"""Variants of the flat depth-2 family for the sub-range |F| < 2^255 (B <= 2^127 - 1).

V1: block pairs, cost = |d1| + |d2| + |root1 - root2|  (27 coordinates)
V2: block pairs with equal roots forced, cost = |d1| + |d2|
V3: every block has root multiplicity 1, cost = |d| per block (18 coordinates)
For each variant: family size, and for cost balls m: N(D_m), |D_m| (all vectors of cost <= m,
odd costs included), g = floor(2^22 / (2 |D_m|)), list/MCA requirement checks."""

import argparse

if __name__ == "__main__":
    argparse.ArgumentParser(description=__doc__, allow_abbrev=False).parse_args()
from math import log2
from itertools import product
from flat_partial_anchor import block_states

H = 2 ** 22
SIZE = 128
st = block_states()  # (size, weight, d, root)

def ball_count(ncoord, m, maxabs=2):
    poly = [1]
    for _ in range(ncoord):
        new = [0] * (len(poly) + maxabs)
        for i, c in enumerate(poly):
            new[i] += c
            for a in range(1, maxabs + 1):
                new[i + a] += 2 * c
        poly = new
    return sum(poly[: m + 1])

def run(name, unit_polys, nunits, ncoord, maxabs=2, MMAX=8):
    # unit_polys: dict (cost, size) -> weight for one unit; nunits identical units
    tot = {(0, 0): 1}
    for _ in range(nunits):
        new = {}
        for (ca, sa), xa in tot.items():
            for (cb, sb), xb in unit_polys.items():
                c, s = ca + cb, sa + sb
                if s <= SIZE and c <= 60:
                    new[(c, s)] = new.get((c, s), 0) + xa * xb
        tot = new
    full = sum(v for (c, s), v in tot.items() if s == SIZE)
    print(f"{name}: family 2^{log2(full):.4f}" if full else f"{name}: empty")
    need_l = 256 * (2 ** 127 - 1)
    need_m = 256 * (2 ** 127 + 2 ** 124)
    N = 0
    for m in range(MMAX + 1):
        N += tot.get((m, SIZE), 0)
        nd = ball_count(ncoord, m, maxabs)
        g = H // (2 * nd)
        if N:
            print(f"  m={m} N=2^{log2(N):.4f} list={'OK' if N > need_l else '--'} "
                  f"mca={'OK' if N > need_m else '--'} |D|<={nd} g={g}")

# V1
Q = {}
for (s1, w1, d1, r1), (s2, w2, d2, r2) in product(st, st):
    k = (abs(d1) + abs(d2) + abs(r1 - r2), s1 + s2)
    Q[k] = Q.get(k, 0) + w1 * w2
run("V1 pairs", Q, 9, 27)
# V2
Q2 = {}
for (s1, w1, d1, r1), (s2, w2, d2, r2) in product(st, st):
    if r1 != r2:
        continue
    k = (abs(d1) + abs(d2), s1 + s2)
    Q2[k] = Q2.get(k, 0) + w1 * w2
run("V2 equal roots", Q2, 9, 18)
# V3
Q3 = {}
for (s1, w1, d1, r1) in st:
    if r1 != 1:
        continue
    k = (abs(d1), s1)
    Q3[k] = Q3.get(k, 0) + w1
run("V3 root=1", Q3, 18, 18)
# V3b: root in {0,1,2} free per block but cost counts nothing for roots? (invalid: roots differ)
