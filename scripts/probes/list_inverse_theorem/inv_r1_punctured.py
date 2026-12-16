#!/usr/bin/env python3
"""Theorem R1 on the punctured quotient domain D = mu_s minus {1} (the setting of R(s)), code RS[D, m],
agreement m+1, e = |D| - m - 1.  The proof of Theorem R1 uses only: D subset mu_s (so the involution lemma
on mu_s bounds 2-cycles inside D), the algebraic Lemmas 3.1-3.7 (valid for any evaluation set), and the
class counts, which on D are subset-sum counts in Z/s - {0}.
  P_D  = max_c #{T subset D, |T| = e, prod T = c}            (= R(s) when e = s-1-(m+1))
  P1_D = max_{y in D, c} #{T subset D, y in T, ...}           (subsets of Z/s - {0, a} of size e-1)
  P2_D = max_{y,y' in D, c} #{T supseteq {y, y'}, ...}        (subsets of Z/s - {0, a, b} of size e-2)
  C = binom(|D|, e-2),  L2 <= binom(|D|, m)/binom(m+2, 2).
"""
from math import comb
from fractions import Fraction
import sys
from inv_r1_bound import count_sum_avoid0

_BASE = {}
def avoid_counts(s, forb, jmax):
    """N[j][r] = #{j-subsets of Z/s - ({0} cup forb) with sum r}, by inclusion recursion."""
    # start from subsets avoiding {0}
    key = (s, jmax)
    if key not in _BASE:
        _BASE[key] = [[count_sum_avoid0(s, j, r) for r in range(s)] for j in range(jmax + 1)]
    cur = _BASE[key]
    for a in forb:
        new = []
        prev = [1 if r == 0 else 0 for r in range(s)]
        new.append(prev)
        for j in range(1, jmax + 1):
            row = [cur[j][r] - new[j - 1][(r - a) % s] for r in range(s)]
            new.append(row)
        cur = new
    return cur

def bounds(s, m, c, P2_pairs=None):
    D = s - 1
    e = D - m - 1
    PD = max(count_sum_avoid0(s, e, r) for r in range(s))
    P1 = 0
    for a in range(1, s):
        N = avoid_counts(s, [a], e - 1)
        P1 = max(P1, max(N[e - 1]))
    # P2: pairs {a, b}; by the unit action we may take a = 2^i
    P2 = 0
    a = 1
    while a < s:
        for b in range(1, s):
            if b == a:
                continue
            N = avoid_counts(s, [a, b], e - 2)
            P2 = max(P2, max(N[e - 2]))
        a *= 2
    C = comb(D, e - 2)
    L2 = Fraction(comb(D, m), comb(m + 2, 2))
    best, argj = Fraction(0), None
    for j in range(1, e - 1):
        lam = min(j, e - j)
        nu = Fraction(e * (e - 1 - lam), 2)
        PJ = P1 if j == 1 else P2
        PJ = min(PJ, comb(D - j, e - j))
        coef = 1 - Fraction(j * (e - j) - j) / nu
        B = max(Fraction(0), PJ * coef) + c * C / nu + L2
        if B > best:
            best, argj = B, j
    return PD, P1, P2, best, argj

if __name__ == "__main__":
    if not all(a.isascii() and a.isdigit() for a in sys.argv[1:]):
        sys.exit("usage: inv_r1_punctured.py [S ...]")
    try:
        sizes = [int(a) for a in sys.argv[1:]] or [32, 64]
    except ValueError:
        sys.exit("S values must be integers")
    if any(s < 16 or s & (s - 1) for s in sizes):
        sys.exit("S must be a power of two at least 16: the domain is mu_s "
                 "at rates 1/2 and 1/4")
    if len(set(sizes)) != len(sizes):
        sys.exit("S values must not repeat an earlier size")
    for s in sizes:
        for den in ((2, 4) if s <= 64 else (2,)):
            m = s // den
            for c in (3, 5):
                PD, P1, P2, B, j = bounds(s, m, c)
                print(f"s={s} rate 1/{den} (m={m}, |D|={s-1}, e={s-1-m-1}): P_D={PD} (R(s)), P1/P={float(Fraction(P1,PD)):.4f}, "
                      f"P2/P={float(Fraction(P2,PD)):.4f}; c={c}: max_j B_j/P_D = {float(B/PD):.4f} at j={j} -> {'BITES' if B < PD else 'no'}", flush=True)
