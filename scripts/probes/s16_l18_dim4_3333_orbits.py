#!/usr/bin/env python3
"""Lane 18: orbit census for the (3,3,3,3) output of s16_l18_dim4_3333.c.

Input: the out-file of `s16_l18_dim4_3333 N marked FILE` (one line per quadruple outside the
common-product class: four set masks in hex, class code, dihedral flag).  The condition
det(1, e1, e2, e3) = 0 is invariant under rotations x -> zeta^c x and under the Galois group
x -> x^u (u odd), so solutions come in orbits of the affine group x -> u x + c on exponents
(order n * n/2).  This script counts orbits per class and records stabiliser sizes, so that
n = 16 and n = 32 can be compared orbit by orbit.  Every orbit meets the marked set.

Class codes: -1 = three of the cubics already dependent; otherwise support bits of
(alpha, beta, gamma, delta): a = 8, b = 4, c = 2, d = 1 (15 = 'abcd', 12 = 'ab').

usage: s16_l18_dim4_3333_orbits.py N FILE [REPS]
(REPS: write one line per orbit: class, stabiliser size, the four masks of its least member)
"""
import sys, collections
import numpy as np

n = int(sys.argv[1])
rows = []
for line in open(sys.argv[2]):
    a, b, c, d, cl, sym = line.split()
    rows.append((int(a, 16), int(b, 16), int(c, 16), int(d, 16), int(cl), int(sym)))
M = np.array([r[:4] for r in rows], dtype=np.uint64)
CL = np.array([r[4] for r in rows]); SY = np.array([r[5] for r in rows])
NB = (n + 7) // 8

def table(u, c):
    t = np.zeros((NB, 256), dtype=np.uint64)
    for pos in range(NB):
        for v in range(256):
            m = 0
            for bit in range(8):
                if v >> bit & 1:
                    x = pos * 8 + bit
                    if x < n:
                        m |= 1 << ((u * x + c) % n)
            t[pos, v] = m
    return t

def image(Mm, t):
    out = np.zeros_like(Mm)
    for pos in range(NB):
        out |= t[pos][((Mm >> np.uint64(8 * pos)) & np.uint64(255)).astype(np.int64)]
    return out

def key(Mm):
    S = np.sort(Mm, axis=1)
    sh = np.uint64(n)
    return (S[:, 0] << sh) | S[:, 1], (S[:, 2] << sh) | S[:, 3]

assert n <= 32
best_hi, best_lo = key(M)
base_hi, base_lo = best_hi.copy(), best_lo.copy()
stab = np.zeros(len(M), dtype=np.int64)
for u in range(1, n, 2):
    for c in range(n):
        t = table(u, c)
        hi, lo = key(image(M, t))
        stab += (hi == base_hi) & (lo == base_lo)
        better = (hi < best_hi) | ((hi == best_hi) & (lo < best_lo))
        best_hi = np.where(better, hi, best_hi); best_lo = np.where(better, lo, best_lo)

names = {-1: 'dep', 15: 'abcd', 12: 'ab'}
reps = open(sys.argv[3], 'w') if len(sys.argv) > 3 else None
lowmask = (1 << n) - 1
print(f"n = {n}: {len(M)} marked quadruples outside the common-product class")
for cl in sorted(set(CL.tolist())):
    sel = CL == cl
    keys = set(zip(best_hi[sel].tolist(), best_lo[sel].tolist()))
    st = collections.Counter()
    seen = set()
    for i in np.flatnonzero(sel):
        k = (int(best_hi[i]), int(best_lo[i]))
        if k in seen: continue
        seen.add(k); st[int(stab[i])] += 1
        if reps:
            reps.write(f"{cl} {int(stab[i])} {k[0] >> n:x} {k[0] & lowmask:x} {k[1] >> n:x} {k[1] & lowmask:x}\n")
    allev = int(((M[sel] & np.uint64(int('AAAAAAAAAAAAAAAA'[: n // 4], 16))) == 0).all(axis=1).sum())
    print(f"  class {names.get(cl, cl)}: {int(sel.sum())} marked quadruples, {int(SY[sel].sum())} with a "
          f"dihedral symmetry, {len(keys)} orbits under x -> u x + c (u odd); stabiliser sizes "
          f"{dict(sorted(st.items()))}; marked quadruples inside mu_(n/2): {allev}")
