#!/usr/bin/env python3
"""Optimise the monomial Wronskian bound  y <= (w1+w2)/M + (M-1) x / 2  over exponent sets Lambda.

For a correspondence component with generic S-structure (no place where x and y are both 0/inf),
Sum_Q max_{lambda} <lambda, e(Q)> = n a (w1 + w2), w_i = max lambda_i - min lambda_i, and the
Wronskian of {u^lambda - 1 : lambda != 0} gives P <= n a (w1+w2)/M + (M-1) chi/2 with
M = |Lambda| - 1 <= (w1+1)(w2+1) - 1.  Only w1 + w2 < M matters for a bound below 1, and
(M-1) x / 2 >= target kills M >= 1 + 2 target / x, so the search below is exhaustive for x >= x_min.
"""

import argparse

if __name__ == "__main__":
    argparse.ArgumentParser(description=__doc__, allow_abbrev=False).parse_args()
from fractions import Fraction as F

def best(x, target=F(3, 4)):
    res = []
    Mmax = int(1 + 2 * target / x) + 1
    for M in range(1, Mmax + 1):
        for w1 in range(0, M + 1):
            for w2 in range(0, M + 1 - w1):
                if (w1 + 1) * (w2 + 1) - 1 < M or w1 + w2 == 0:
                    continue
                val = F(w1 + w2, M) + (M - 1) * x / 2
                res.append((val, w1, w2, M))
    return min(res)

for x in [F(1, 100), F(1, 50), F(1, 24), F(1, 16), F(1, 12), F(1, 8), F(1, 4), F(3, 8), F(1, 2)]:
    v, w1, w2, M = best(x)
    print(f"x={str(x):>5}: best bound y <= {float(v):.4f} at widths ({w1},{w2}), M={M}; "
          f"unit square gives {float(F(2,3)+x):.4f}")
# threshold where the unit square stops being optimal
lo, hi = F(1, 1000), F(1, 2)
for _ in range(40):
    mid = (lo + hi) / 2
    v, w1, w2, M = best(mid)
    if (w1, w2, M) == (1, 1, 3) or v == F(2, 3) + mid:
        hi = mid
    else:
        lo = mid
print(f"unit square optimal for x >= {float(hi):.5f}")
