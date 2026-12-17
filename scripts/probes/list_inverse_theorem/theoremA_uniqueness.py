#!/usr/bin/env python3
"""Uniqueness consequences of Theorem A at agreement k+1 (all members, i.e. agreement >= k+1).

Cases by the product distance j = delta_P(w) (distance from x*w to RS[k+2]):
  j = 0              : product centre, list = product class (exact).
  j = 1  (W = {y})   : |list| <= PC(G\\y) + theta_1      (members at agreement >= k+2 lie in the product class on G\\y)
  j = 2  (W = {y,y'}): |list| <= PC(G\\W) + theta_2 + C(n-2, e-3)/C(e-1,2)
                        (last term: members agreeing at both anchors and on k points of G\\W; Lemma R2 restricted to
                         error sets avoiding W)
  j >= e-2 (no decomposition): |list| <= theta_far + L2bound
  3 <= j <= e-3      : not covered (possible second decomposition; see report).
where theta_j uses only (e-2)-sets R not containing W.  PC(G\\W) is computed exactly by DP for every W up to symmetry."""

if __name__ == "__main__":
    import sys as _sys
    if len(_sys.argv) > 1:
        _sys.exit("usage: theoremA_uniqueness.py")

from math import comb
from fractions import Fraction
from theoremA_constants import PC, theta_far, L2bound

def pc_avoid(n, k, W):
    j = k + 1
    cnt = [[0] * n for _ in range(j + 1)]
    cnt[0][0] = 1
    for x in range(n):
        if x in W:
            continue
        for c in range(j, 0, -1):
            row, prev = cnt[c], cnt[c - 1]
            for r in range(n):
                if prev[r]:
                    row[(r + x) % n] += prev[r]
    return max(cnt[j])

def theta_W(n, k, w):
    e = n - k - 1
    h = (k + 3) // 2
    nR = comb(n, e - 2) - comb(n - w, e - 2 - w)
    nS = comb(n, e - 3) - comb(n - w, e - 3 - w)
    return Fraction(3 * nR, comb(e, 2)) + Fraction(2 * max(h - 3, 0) * nS, (e - 2) * comb(e, 2))

if __name__ == "__main__":
    for n in [16, 32, 64, 128]:
        for den in [2, 4]:
            k = n // den
            e = n - k - 1
            pc = PC(n, k)
            pc1 = pc_avoid(n, k, {0})
            pc2 = max(pc_avoid(n, k, {0, w}) for w in range(1, n // 2 + 1))
            t1 = theta_W(n, k, 1)
            t2 = theta_W(n, k, 2)
            r2 = Fraction(comb(n - 2, e - 3), comb(e - 1, 2))
            tf = theta_far(n, k)
            l2 = L2bound(n, k)
            c1 = pc1 + t1
            c2 = pc2 + t2 + r2
            c0 = tf + l2
            print(f"n={n} rate 1/{den}: PC={pc}  j=1: {float(c1/pc):.3f}  j=2: {float(c2/pc):.3f}  no-decomp: {float(c0/pc):.3f}"
                  f"   (PC1/PC={pc1/pc:.3f}, PC2/PC={pc2/pc:.3f}, theta_far/PC={float(tf/pc):.3f}, L2/PC={float(l2/pc):.3f})"
                  f"  -> unique for j=1: {c1 < pc}, j=2: {c2 < pc}, no decomposition: {c0 < pc}")
