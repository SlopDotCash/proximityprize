"""Independent pure-integer re-check of the order-3 list certificates found by so_list_budget.py
(blockBudget_d / sourceBudget_d from hdcore use a separate DP, not the numpy tables)."""

if __name__ == "__main__":
    import sys as _sys
    if len(_sys.argv) > 1:
        _sys.exit("usage: verify_d3.py")

from hdcore import blockBudget_d, sourceBudget_d, dsip, tsub, blockBudget2, sourceBudget2
from fractions import Fraction as Fr
n = 2**30
def common(A, k, v, d):
    P = dsip(n, A, k, 1, d)
    return sum(P * j * (1 + 2*k*tsub(j, 1))**d for j in range(v+1))
cases = [  # (d, den, m, W, A, logB)
    (3, 2, 93, 52, 729949848, 127),
    (3, 4, 89, 70, 483844342, 127),
    (3, 8, 85, 81, 321176533, 127),
    (3, 16, 80, 89, 214692631, 127),
    (2, 2, 320, 141, 733003670, 96),
    (2, 4, 294, 185, 489850258, 96),
    (2, 8, 269, 205, 327945727, 96),
    (2, 16, 243, 219, 220861892, 96),
]
for (d, den, m, W, A, logB) in cases:
    k = n // den; D = k - 1
    v = (m*A - 1) // D
    assert m*A <= D*(v+1)
    r0 = blockBudget_d(d, m, W, v)
    N = sourceBudget_d(d, D, m*A, W, v)
    ok_cert = n*r0 < N
    # A-1 must fail (minimality) -- recompute v at A-1
    v1 = (m*(A-1) - 1)//D
    ok_min = not (n*blockBudget_d(d, m, W, v1) < sourceBudget_d(d, D, m*(A-1), W, v1))
    L = common(A, k, v, d)
    ok_b = L <= 2**logB
    print(f"d={d} rate 1/{den} m={m} W={W} A={A} e={n-A}: v={v} r0={r0} N={N} n*r0<N {ok_cert}  A-1 fails {ok_min}  list<=2^{logB} {ok_b} (bound {float(L):.4e})")
