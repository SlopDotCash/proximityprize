import sys
if len(sys.argv) > 1:
    sys.exit('usage: test_nomin.py')
from lean_prices import level_price, log_deriv_price, polar_extra_price, guard, sub
from residual_model import N
def level_nomin(low, s, a, n, d, t, W, m, b):
    if W < b * d or m < b:
        return 0
    z = s * sub(s, 1)
    if s > 0 and z < m and guard(s, a, n, d, t, W, m, b):
        lowz = low(n, d, t, W, z, b) if b <= z else 0
        return max(polar_extra_price(s, a, n, d, t, W, m, b), lowz)
    return low(n, d, t, W, m, b)
def chain(levels, fn):
    f = log_deriv_price
    for (s, a) in levels:
        f = (lambda g, s, a: (lambda n, d, t, W, m, b: fn(g, s, a, n, d, t, W, m, b)))(f, s, a)
    return f
worst = 0
for rate, e, r1, s2s in [(2, 309950000, 25, (900, 1000, 1200, 1400)), (4, 529650000, 19, (700, 800, 1000))]:
    d = N//rate - 1; t = N - e
    for lv in ([(1,1),(6,5),(12,10),(24,20)], [(1,1),(4,3),(8,7),(16,14),(32,28)], [(1,1),(8,7),(16,14),(32,28)]):
        A = chain(lv, level_price); B = chain(lv, level_nomin)
        for s2 in s2s:
            for b in range(2, 40):
                for W in (r1*t - 1 - k*d for k in range(0, 8)):
                    if W < b*d: continue
                    x, y = A(N,d,t,W,s2,b), B(N,d,t,W,s2,b)
                    if y > x:
                        worst = max(worst, (y - x)/max(x,1))
print('max relative loss without min:', worst)
