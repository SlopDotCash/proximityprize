#!/usr/bin/env python3
"""Lane 13 (swarm 2026-12-16): classify the non-generic triples dumped by s16_l13_syz_census
(lines "A B C delta1", hex bitmasks of exponent sets in Z/n) by rotation symmetry.

m_inv  = largest m | n such that each of A, B, C is a union of cosets of the subgroup of order m
         (then the triple is the pullback under x -> x^m of a triple on mu_{n/m}, and by
         `minSyz_expand` delta1 = m * delta1(quotient));
m_perm = largest m | n such that rotation by n/m permutes {A, B, C}.
Usage: python3 s16_l13_syz_dump_classify.py n d dumpfile
"""
import sys
from collections import Counter
n, d, path = int(sys.argv[1]), int(sys.argv[2]), sys.argv[3]
full = (1 << n) - 1
def rot(S, s): return ((S << s) | (S >> (n - s))) & full
divs = [m for m in range(1, n + 1) if n % m == 0]
tab = Counter()
for line in open(path):
    a, b, c, d1 = line.split(); T = [int(a, 16), int(b, 16), int(c, 16)]; d1 = int(d1)
    minv = max(m for m in divs if all(rot(S, n // m) == S for S in T) or m == 1)
    mperm = max(m for m in divs if m == 1 or sorted(rot(S, n // m) for S in T) == sorted(T))
    tab[(d1, minv, mperm)] += 1
print(f"n={n} d={d} file={path}: generic delta1={3*d//2}")
for (d1, minv, mperm), c in sorted(tab.items()):
    print(f"  delta1={d1} gap={3*d-2*d1} m_inv={minv} m_perm={mperm}: {c} triples"
          + ("  [pullback: delta1(quotient)=%s]" % (d1 / minv) if minv > 1 else ""))
