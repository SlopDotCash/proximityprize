#!/usr/bin/env python3
"""Integral Johnson bound: L codewords of RS[k] on n points, each agreeing with w on >= t points, pairwise agreeing
on <= k-1 points.  With s_x = #members agreeing with w at x: sum_x s_x >= tL and sum_x C(s_x,2) <= (k-1) C(L,2).
Minimising sum C(s_x,2) under sum s_x = S over n integer terms gives the balanced vector, so L is impossible as soon as
balanced(n, tL) > (k-1) C(L,2) (and then every larger L is impossible too, since a larger list contains an L-list).
For k = 2 also the point-degree bound: the members through a graph point meet pairwise only there, so at most
floor((n-1)/(t-1)) members pass through it, and L <= n floor((n-1)/(t-1)) / t."""

import argparse

if __name__ == "__main__":
    argparse.ArgumentParser(description=__doc__, allow_abbrev=False).parse_args()
from math import comb
def balanced(n, S):
    q, r = divmod(S, n)
    return r * comb(q + 1, 2) + (n - r) * comb(q, 2)
def ij_max(n, k, t, Lcap):
    for L in range(2, Lcap):
        if balanced(n, t * L) > (k - 1) * comb(L, 2):
            return L - 1
    return None
for n in [16, 32]:
    for den in [2, 4, 8, 16]:
        k = n // den
        for r in [1, 2, 3, 4]:
            t = k + r
            if 2 * (n - t) < n - k + 1:
                continue
            m = ij_max(n, k, t, 10**5)
            extra = f"; point-degree bound {n * ((n - 1) // (t - 1)) // t}" if k == 2 else ""
            print(f"n={n} k={k} (rate 1/{den}) t={t} (r={r}): integral Johnson allows L <= {m}{extra}")
