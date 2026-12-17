import sys
if len(sys.argv) > 1:
    sys.exit('usage: edge_scan.py')
from mirror import N, sub, shape_ok, j_bound
from optimize_mirror import min_s
def feasible(rate, e, p, r1, u1, dv=0, hdiv=256, hi=1 << 22):
    d = N // rate - 1; t = N - e; H = e // hdiv + 1; c = t - e // H
    v1 = (sub(r1 * t, p * u1 * d) - 1) // d - dv
    return min_s(r1, v1, u1, p, N, d, t, c, hi=hi)
for rate, p, r1, u1, lo, hi in [(2, 0, 24, 0, 309_900_000, 310_100_000), (2, 4, 24, 1, 309_900_000, 310_100_000), (2, 5, 24, 1, 309_900_000, 310_100_000),
                                (4, 0, 18, 0, 529_400_000, 530_000_000), (4, 3, 18, 1, 529_400_000, 530_000_000), (4, 4, 18, 1, 529_400_000, 530_000_000), (4, 5, 18, 1, 529_400_000, 530_000_000)]:
    a, b = lo, hi
    while b - a > 1000:
        mid = (a + b) // 2
        if feasible(rate, mid, p, r1, u1) is not None:
            a = mid
        else:
            b = mid
    print(rate, p, r1, u1, 'max feasible e ~', a, 's at a:', feasible(rate, a, p, r1, u1), 's at a-20000:', feasible(rate, a - 20000, p, r1, u1))
