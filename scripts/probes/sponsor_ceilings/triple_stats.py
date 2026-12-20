#!/usr/bin/env python3
"""Per-block-pair statistics of the sibling-difference triples in the flat depth-2 family."""

import argparse

if __name__ == "__main__":
    argparse.ArgumentParser(description=__doc__, allow_abbrev=False).parse_args()
from math import log2
from itertools import product
from flat_partial_anchor import block_states, W2

st = block_states()
pairs = {}
for (s1, w1, d1, r1), (s2, w2, d2, r2) in product(st, st):
    key = (d1, d2, r1 - r2)
    poly = pairs.setdefault(key, {})
    poly[s1 + s2] = poly.get(s1 + s2, 0) + w1 * w2
# saddle point: the family needs average pair size 128/9 = 14.22; weight u^size
import math
def mass(poly, u):
    return sum(w * u ** s for s, w in poly.items())
tot = {}
for p in pairs.values():
    for s, w in p.items():
        tot[s] = tot.get(s, 0) + w
# find u with mean size 128/9
lo, hi = 0.01, 100.0
for _ in range(200):
    mid = math.sqrt(lo * hi)
    m = sum(s * w * mid ** s for s, w in tot.items()) / mass(tot, mid)
    if m < 128 / 9:
        lo = mid
    else:
        hi = mid
u = mid
print("saddle u =", u)
rows = sorted(((mass(p, u), k) for k, p in pairs.items()), reverse=True)
m0 = mass(pairs[(0, 0, 0)], u)
print("triples:", len(rows), " total/d0 =", mass(tot, u) / m0)
for mv, k in rows:
    print(k, f"{mv / m0:.4f}", f"cost~{log2(m0 / mv):.2f}")
