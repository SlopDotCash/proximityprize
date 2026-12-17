"""Is any first-order squarefree MCA certificate beyond Johnson within B = 2^64 at n = 2^30?"""

if __name__ == "__main__":
    import sys as _sys
    if len(_sys.argv) > 1:
        _sys.exit("usage: fo_mca_64.py")

from fo_mca_opt import *
from math import isqrt
B = 2.0**64
for (den, k) in RATES:
    AJ = isqrt(n*(k-1)) + 1   # least A with A^2 > n(k-1)
    best = None
    for m in range(2, 61):
        try:
            r = best_m(k, m, B, Mw=max(3, m//4), mustep=1)
        except Exception as ex:
            r = None
        if r and (best is None or r[0] < best[0]): best = r
    if best is None:
        print(f"rate 1/{den}: no feasible certificate at all for m <= 60")
    else:
        A, m, M, mu = best
        print(f"rate 1/{den}: best A={int(A)} (Johnson needs A <= {AJ-1} to beat; A_J={AJ}) beyond Johnson: {A < AJ}; m={m} M={M} mu={mu}")
