#!/usr/bin/env python3
"""Asymptotic form of Theorem R1 for n = 2^nu up to 2^30 (main terms of the class counts).
Class counts: P = C(n,e)/n (1 + eps), P_1 <= C(n-1,e-1)/n (1+eps), P_2 <= C(n-2,e-2)/n (1+eps),
with |eps| <= n^2 2^{-n/2}: the Ramanujan-sum terms with d >= 2 are at most sum_{d>=2} phi(d) C(n/d, e/d)
<= n C(n/2, floor(e/2)), and C(n/2, e/2)/C(n,e) <= 2^{-n/2} n.  For n >= 128 eps < 1e-15, so the
main-term ratios below are exact to that accuracy; for n <= 1024 they agree with inv_r1_bound2.out."""

import argparse

if __name__ == "__main__":
    argparse.ArgumentParser(description=__doc__, allow_abbrev=False).parse_args()
from fractions import Fraction
def ratio_terms(n, k, c):
    e = n - k - 1
    best, argj = 0.0, None
    L2 = 2.0 * n / ((n - k) * (k + 2))
    for j in range(1, e - 1):
        lam = min(j, e - j)
        nu = e * (e - 1 - lam) / 2.0
        if j == 1:
            PJ = e / n
        else:
            PJ = e * (e - 1) / (n * (n - 1))
            # trivial bound P_J <= C(n-j, e-j)  ->  ratio n * prod_{i<j} (e-i)/(n-i)
            tr = float(n)
            for i in range(j):
                tr *= (e - i) / (n - i)
                if tr < PJ:
                    break
            PJ = min(PJ, tr)
        coef = 1 - (j * (e - j) - j) / nu
        B = max(0.0, PJ * coef) + c * n * e * (e - 1) / ((n - e + 2) * (n - e + 1) * nu) + L2
        if B > best:
            best, argj = B, j
        if j > 64 and j < e - 64:
            # the bound is monotone in the middle range; jump to the symmetric end
            continue
    return best, argj

if __name__ == "__main__":
    for c in (3, 5):
        print(f"c = {c}")
        for den in (2, 4, 8, 16):
            first = None
            rows = []
            for nu in range(6, 31):
                n = 1 << nu
                k = n // den
                if n > 1 << 16:
                    # evaluate only j in {1, 2, e//2} region analytically (others dominated)
                    e = n - k - 1
                    vals = []
                    for j in (1, 2, 3, e // 2):
                        lam = min(j, e - j); nuj = e * (e - 1 - lam) / 2.0
                        PJ = e / n if j == 1 else min(e * (e - 1) / (n * (n - 1)), n * ((e / n) ** j))
                        coef = 1 - (j * (e - j) - j) / nuj
                        vals.append(max(0.0, PJ * coef) + c * n * e * (e - 1) / ((n - e + 2) * (n - e + 1) * nuj) + 2.0 * n / ((n - k) * (k + 2)))
                    b = max(vals); aj = None
                else:
                    b, aj = ratio_terms(n, k, c)
                rows.append((n, b))
                if b < 1 and first is None:
                    first = n
            print(f"  rate 1/{den}: theorem bites from n = {first}; ratio at n=2^30: {rows[-1][1]:.6f}; " +
                  ", ".join(f"n=2^{r[0].bit_length()-1}:{r[1]:.3f}" for r in rows[:12]))
