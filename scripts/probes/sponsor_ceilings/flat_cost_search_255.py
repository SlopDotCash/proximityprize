#!/usr/bin/env python3
"""Flat depth-2 family (rate 1/2, level 256): choose the slot set D as a cost ball with
saddle-point costs per block-pair triple, count N(D) and |D| exactly, report the gain g."""

import argparse

if __name__ == "__main__":
    argparse.ArgumentParser(description=__doc__, allow_abbrev=False).parse_args()
import sys
from math import log2, floor
from itertools import product
from flat_partial_anchor import block_states

H = 2 ** 22
SIZE = 128
st = block_states()
pairs = {}
for (s1, w1, d1, r1), (s2, w2, d2, r2) in product(st, st):
    key = (d1, d2, r1 - r2)
    poly = pairs.setdefault(key, {})
    poly[s1 + s2] = poly.get(s1 + s2, 0) + w1 * w2
u = 1.1015820961548592
def mass(p):
    return sum(w * u ** s for s, w in p.items())
m0 = mass(pairs[(0, 0, 0)])
rcost = {k: log2(m0 / mass(p)) for k, p in pairs.items()}

def run(alpha, MMAX):
    cost = {k: int(round(alpha * c)) for k, c in rcost.items()}
    # Q as dict (cost, size) -> weight ; F as dict cost -> number of triples
    Q = {}
    F = {}
    for k, p in pairs.items():
        c = cost[k]
        if c > MMAX:
            continue
        F[c] = F.get(c, 0) + 1
        for s, w in p.items():
            Q[(c, s)] = Q.get((c, s), 0) + w
    tot = {(0, 0): 1}
    cnt = {0: 1}
    for _ in range(9):
        new = {}
        for (ca, sa), xa in tot.items():
            for (cb, sb), xb in Q.items():
                c, s = ca + cb, sa + sb
                if c <= MMAX and s <= SIZE:
                    new[(c, s)] = new.get((c, s), 0) + xa * xb
        tot = new
        newc = {}
        for ca, xa in cnt.items():
            for cb, xb in F.items():
                if ca + cb <= MMAX:
                    newc[ca + cb] = newc.get(ca + cb, 0) + xa * xb
        cnt = newc
    need = 256 * (2 ** 127 + 2 ** 124)
    needm = 256 * (2 ** 127 + 2 ** 124)
    N = 0
    nd = 0
    best = None
    for m in range(MMAX + 1):
        N += tot.get((m, SIZE), 0)
        nd += cnt.get(m, 0)
        g = H // (2 * nd)
        if N > need and best is None:
            best = (m, N, nd, g, N > needm)
    return best

for alpha in [0.5, 0.75, 1.0, 1.25, 1.5, 2.0, 2.5, 3.0, 4.0, 5.0]:
    MMAX = int(alpha * 12) + 1
    b = run(alpha, MMAX)
    if b:
        m, N, nd, g, okm = b
        print(f"alpha={alpha}: m={m} N=2^{log2(N):.4f} |D|={nd} K={2*nd} g={g} mca_ok={okm}")
    else:
        print(f"alpha={alpha}: not reached by MMAX={MMAX}")
