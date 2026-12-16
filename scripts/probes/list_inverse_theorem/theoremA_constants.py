#!/usr/bin/env python3
"""Explicit constants of Theorem A (agreement k+1 on mu_n) and the resulting thresholds.

PC(n,k)   = max_c #{(k+1)-subsets of Z/n with sum = c}       (product classes; exact, Ramanujan-sum formula)
PC1(n,k)  = max_c #{(k+1)-subsets of Z/n \\ {0} with sum = c}  (one anchor removed)
theta_far = [3 C(n,e-2) + 2 max(h-3,0) C(n,e-3)/(e-2)] / C(e,2),  e = n-k-1, h = floor((k+3)/2)
theta_1   = refined remainder for one anchor y: R ranges over (e-2)-sets avoiding y:
            [3 C(n-1,e-2) + 2 max(h-3,0) C(n-1,e-3)/(e-2)] / C(e,2)
L2bound   = sum_{r>=2} C(n, e_r - 2)/C(e_r, 2), e_r = n-k-r  (members at agreement >= k+2; Lemma R2)
Formulas for the class counts are checked against a direct dynamic programme for n <= 64."""

if __name__ == "__main__":
    import sys as _sys
    if len(_sys.argv) > 1:
        _sys.exit("usage: theoremA_constants.py")
    if not __debug__:
        _sys.exit("Run with assertions enabled")

from math import comb, gcd
from fractions import Fraction
import sys

def mobius(m):
    res, q, x = 1, 2, m
    while q * q <= x:
        if x % q == 0:
            x //= q
            if x % q == 0:
                return 0
            res = -res
        q += 1
    if x > 1:
        res = -res
    return res

def ramanujan(d, r):
    # c_d(r) = sum_{f | gcd(d,r)} mu(d/f) f
    g = gcd(d, r) if r else d
    return sum(mobius(d // f) * f for f in range(1, g + 1) if g % f == 0 and d % f == 0)

def subset_sum_counts(s, j):
    """dict r -> #{j-subsets of Z/s with sum = r}, s a power of two"""
    out = {}
    for r in range(s):
        tot = 0
        d = 1
        while d <= s:
            if s % d == 0 and j % d == 0:
                tot += (-1) ** (j + j // d) * comb(s // d, j // d) * ramanujan(d, r)
            d *= 2
        assert tot % s == 0
        out[r] = tot // s
    return out

def subset_sum_counts_punct(s, j):
    """#{j-subsets of Z/s minus {0} with sum = r}"""
    out = {}
    for r in range(s):
        tot = 0
        d = 1
        while d <= s:
            if s % d == 0:
                tot += (-1) ** (j + j // d) * comb(s // d - 1, j // d) * ramanujan(d, r)
            d *= 2
        assert tot % s == 0, (s, j, r, tot)
        out[r] = tot // s
    return out

def dp_counts(s, j, avoid=()):
    # direct DP for checking
    cnt = [[0] * s for _ in range(j + 1)]
    cnt[0][0] = 1
    for x in range(s):
        if x in avoid:
            continue
        for c in range(j, 0, -1):
            row, prev = cnt[c], cnt[c - 1]
            for r in range(s):
                if prev[r]:
                    row[(r + x) % s] += prev[r]
    return {r: cnt[j][r] for r in range(s)}

def PC(n, k):
    return max(subset_sum_counts(n, k + 1).values())

def PC1(n, k):
    return max(subset_sum_counts_punct(n, k + 1).values())

def theta_far(n, k):
    e = n - k - 1
    h = (k + 3) // 2
    return Fraction(3 * comb(n, e - 2), comb(e, 2)) + Fraction(2 * max(h - 3, 0) * comb(n, e - 3), (e - 2) * comb(e, 2))

def theta_1(n, k):
    e = n - k - 1
    h = (k + 3) // 2
    return Fraction(3 * comb(n - 1, e - 2), comb(e, 2)) + Fraction(2 * max(h - 3, 0) * comb(n - 1, e - 3), (e - 2) * comb(e, 2))

def L2bound(n, k):
    N = n - k
    tot = Fraction(0)
    for r in range(2, N + 1):
        er = N - r
        if er >= 2:
            tot += Fraction(comb(n, er - 2), comb(er, 2))
        else:
            tot += comb(n, er)
    return tot

if __name__ == "__main__":
    # self-check of the class-count formulas
    for s in [8, 16, 32, 64]:
        for j in range(0, s + 1):
            assert subset_sum_counts(s, j) == dp_counts(s, j), (s, j)
            if j <= s - 1:
                assert subset_sum_counts_punct(s, j) == dp_counts(s, j, avoid=(0,)), (s, j)
    print("class-count formulas agree with direct DP for s <= 64")
    print(f"{'n':>6} {'rate':>5} {'PC':>12} {'PC1/PC':>7} {'theta_far/PC':>12} {'theta_1/PC':>10} {'L2/PC':>9}  "
          f"inverse(list>theta_far+L2 => anchored)  uniqueness(PC1+theta_1+L2 < PC, one anchor)")
    for nu in range(4, 13):
        n = 2 ** nu
        for den in [2, 4, 8, 16]:
            k = n // den
            if k < 1 or n - k - 1 < 4:
                continue
            pc = PC(n, k)
            pc1 = PC1(n, k)
            tf = theta_far(n, k)
            t1 = theta_1(n, k)
            l2 = L2bound(n, k)
            inv = tf + l2 < pc
            uni = pc1 + t1 + l2 < pc
            print(f"{n:>6} {('1/'+str(den)):>5} {pc:>12.4g} {float(Fraction(pc1, pc)):>7.4f} {float(tf / pc):>12.4f} "
                  f"{float(t1 / pc):>10.4f} {float(l2 / pc):>9.2e}  {str(inv):>8}  {str(uni):>8}")
        sys.stdout.flush()
