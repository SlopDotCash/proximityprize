#!/usr/bin/env python3
"""CONDITIONAL estimate: what the p = 0 row of the Lean pipeline would give if the logarithmic
pole height C0 = 2AG + 2Wm (CoordinateChartAndHeightSum) were replaced by the written bound
m * ((6b+2)W - 3b^2 d - 3 x^2/t - 2x), x = max(0, W - t).

Attribution (docs/research/proximity-gap/audits/2026-11-28-p2-mca-half-quarter.md, gaps g2, g3):
* g2 is the Gauss-graph framework  sum_i c_i <= L.H_Y + L.A  with  L.H_Y <= 2Wm
  (gauss-polar-section-heights.md); with the trivial L.A <= 6bWm it gives the pure Gauss-graph
  bound (6b+2)Wm;
* the sparse-volume term -3b^2 d m is the lambda = 0 case of g3, the sparse-Bezout bound
  L.A <= m(6bW - 3b^2 d) of half-sparse-gauss-window.md;
* the terms -3x^2/t - 2x are the lambda terms of g3 (half-blowup-gauss-window.md).
`nolambda` drops the lambda terms, i.e. it assumes g2 and the lambda = 0 case of g3.

Only the dominant table row is evaluated: one residual factor of value degree b = v1 with
W = r1 t - 1 and m = s2, no removed head.  The price is the minimum over the levels without the
max with lower levels that chainPrice adds.  So "fits" is a necessary condition for that row, not
a proof.  The linear row s1 + v1 L of the same shapes is printed separately."""
from math import comb
from mirror import N, BUDGET, sub, shape_ok, j_bound
from optimize_mirror import min_s


LAMBDA = True


def gauss_height(n, d, t, W, b):
    x = max(0, W - t) if LAMBDA else 0
    return sub((6 * b + 2) * W, 3 * b * b * d + (3 * x * x) // t + 2 * x)


def price_gauss(levels, n, d, t, W, m, b):
    """Stacked polar levels with C0 replaced by m * gauss_height (no min with lower levels)."""
    H = gauss_height(n, d, t, W, b)
    G = sub((2 * b - 2) * m, b * (b - 1))
    best = None
    for (s, a) in levels:
        h = comb(s + 2, 2)
        gap = sub(sub(a * h * t, comb(a + 2, 3) * n), (s * (s + 1) * (s + 2) // 3) * d)
        if gap == 0 or s * sub(s, 1) >= m:
            continue
        loss = (G + m) * n
        val = G + 2 * b * m + s * sub(m * sub(m, 1), sub(m, b) * sub(sub(m, b), 1)) + \
            (h * (a * loss + s * m * H)) // gap
        best = val if best is None else min(best, val)
    return best


LEVELS = [(48, 42), (32, 28), (24, 20), (16, 14), (12, 10), (8, 7), (6, 5)]

if __name__ == '__main__':
    import sys
    if sys.argv[1:] not in ([], ['nolambda']):
        sys.exit('usage: conditional_gauss.py [nolambda]')
    if len(sys.argv) > 1 and sys.argv[1] == 'nolambda':
        LAMBDA = False
    rate = 2
    d = N // rate - 1
    for e in (311_000_000, 312_000_000, 313_000_000, 313_250_000):
        t = N - e
        rstar = e / (t * t / d - N)
        best = None
        for r1 in range(int(rstar) + 1, int(rstar) + 6):
            v1 = (r1 * t - 1) // d
            s1 = min_s(r1, v1, 0, 0, N, d, t, 0, hi=1 << 22)
            if s1 is None:
                continue
            for r2 in range(int(1.6 * rstar), int(2.4 * rstar) + 2, 3):
                v2 = (r2 * t - 1) // d
                s2 = min_s(r2, v2, 0, 0, N, d, t, 0, hi=1 << 18)
                if s2 is None:
                    continue
                val = price_gauss(LEVELS, N, d, t, r1 * t - 1, s2, v1)
                if val is None:
                    continue
                L = v1 * s2 + v2 * s1
                tot = s1 + max(val, L)
                if best is None or tot < best[0]:
                    best = (tot, (r1, v1, s1), (r2, v2, s2), L)
        lin = best[1][2] + best[1][1] * best[3] if best else None
        print(f'1/{rate} e={e:,} r*={rstar:.1f}: dominant p=0 row {best[:3] if best else None}, '
              f'{"fits" if best and best[0] <= BUDGET else "over"}; linear row s1 + v1 L = '
              f'{lin:,} ({"fits" if lin is not None and lin <= BUDGET else "over"})', flush=True)
