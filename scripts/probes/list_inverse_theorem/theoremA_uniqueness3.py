#!/usr/bin/env python3
"""Refined uniqueness consequences of Theorem A at agreement k+1 (full list, agreement >= k+1), using the consumption
lemma (verify_consumption.py): a member with support size s <= e-1 owns cons(s) = C(n-s, e-2-s) + s C(n-s, e-1-s)
(e-2)-sets R, which are of type Z or S and therefore unavailable to the remainder count.  So every low-radius member
costs 3 cons(s)/C(e,2) units of the remainder budget theta_far, and
   no decomposition:   |list| <= theta_far + sum_{r>=2} max(0, 1 - 3 cons_r / C(e,2)) M_r,
   M_r = C(n, e_r - 2)/C(e_r, 2) (Lemma R2 at agreement exactly k+r, e_r = N - r), M_r = 1 total once 2 e_r < N + 1;
   one anchor:        |list| <= PC(G\\y) + theta_1;
   two anchors:       |list| <= PC(G\\W) + theta_2 + max(0, 1 - 6/e) C(n-2, e-3)/C(e-1, 2);
   >= 3 anchors, single decomposition: |list| <= PC_3 + theta_far + sum_r max(0, 1 - 3 cons_r/C(e,2)) M_r.
The case of two or more product-anchor decompositions (possible only with >= 3 anchors) is not covered."""

if __name__ == "__main__":
    import sys as _sys
    if len(_sys.argv) > 1:
        _sys.exit("usage: theoremA_uniqueness3.py")

from math import comb as _comb
from fractions import Fraction
from theoremA_constants import PC, theta_far
from theoremA_uniqueness import pc_avoid, theta_W

def comb(a, b):
    return _comb(a, b) if 0 <= b <= a else 0

def lowradius_term(n, k):
    N = n - k
    e = N - 1
    tot = Fraction(0)
    unique_done = False
    for r in range(2, N + 1):
        er = N - r
        s = er
        cons = comb(n - s, e - 2 - s) + s * comb(n - s, e - 1 - s)
        coef = max(Fraction(0), 1 - Fraction(3 * cons, comb(e, 2)))
        if 2 * er < N + 1:
            if not unique_done:
                tot += coef * 1     # at most one codeword inside the unique decoding radius, all such r together
                unique_done = True
            continue
        M = min(Fraction(comb(n, er - j), comb(er, j)) for j in range(2, min(r, er) + 1)) if er >= 2 else comb(n, er)
        tot += coef * M
    return tot

def pc3(n, k):
    best = 0
    for a in range(1, n):
        for b in range(a + 1, n):
            # rotation symmetry: W = {0,a,b}; skip if a rotation of the gaps gives a smaller canonical rep
            gaps = sorted([(a, b - a, n - b), (b - a, n - b, a), (n - b, a, b - a)])
            if (a, b - a, n - b) != gaps[0]:
                continue
            best = max(best, pc_avoid(n, k, {0, a, b}))
    return best

if __name__ == "__main__":
    for n, den in [(32, 2), (64, 2), (128, 2), (128, 4), (256, 2), (256, 4)]:
        k = n // den
        e = n - k - 1
        pc = PC(n, k)
        pc1 = pc_avoid(n, k, {0})
        pc2 = max(pc_avoid(n, k, {0, w}) for w in range(1, n // 2 + 1))
        p3 = pc3(n, k) if n <= 64 else pc2
        tf = theta_far(n, k)
        low = lowradius_term(n, k)
        c0 = tf + low
        c1 = pc1 + theta_W(n, k, 1)
        c2 = pc2 + theta_W(n, k, 2) + max(Fraction(0), 1 - Fraction(6, e)) * Fraction(comb(n - 2, e - 3), comb(e - 1, 2))
        c3 = p3 + tf + low
        f = lambda x: f"{float(x / pc):.3f}"
        print(f"n={n} rate 1/{den}: no-decomp {f(c0)}, 1 anchor {f(c1)}, 2 anchors {f(c2)}, >=3 anchors single decomposition {f(c3)}"
              f"  (PC3/PC {'=' if n <= 64 else '<='} {p3/pc:.3f}, low-radius/PC {float(low/pc):.3f})"
              f"  -> product class is the unique maximiser in these cases: {all(c < pc for c in (c0, c1, c2, c3))}")
