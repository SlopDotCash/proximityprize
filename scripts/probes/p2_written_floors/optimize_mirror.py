#!/usr/bin/env python3
"""Shape search against the exact Lean mirror (mirror.py).

usage: optimize_mirror.py RATE ERRORS PMAX [HDIV]
For each conditioning level p it reports the shapes minimizing the residual table maximum.

It searches only the fixed ladders A, B and C below and keeps the 12 companions of least scalar
degree.  Its rate-1/4 stop near 529,612,000 errors is therefore not a limit of the pipeline:
`frontier_search.py` (ladders built for each companion degree, Pareto companions) certifies
rate 1/4 through 529,979,155 errors.
"""
import sys
from mirror import (N, BUDGET, sub, shape_ok, weight, head_mass, j_bound, lin_gap, table_max,
                    table_max_anchored)
ANCHOR = False

LEVELS = {
    'A': [(24, 20), (12, 10), (6, 5), (1, 1)],
    'B': [(32, 28), (16, 14), (8, 7), (4, 3), (1, 1)],
    'C': [(32, 28), (16, 14), (8, 7), (1, 1)],
    'D': [(28, 24), (14, 12), (7, 6), (1, 1)],
}


def min_s(r, v, u, p, n, d, t, c, hi=1 << 24):
    lo = max(r - 1, v)
    if not shape_ok((r, v, hi, u), n, d, t, c, p):
        return None
    while lo < hi:
        mid = (lo + hi) // 2
        if shape_ok((r, v, mid, u), n, d, t, c, p):
            hi = mid
        else:
            lo = mid + 1
    return lo


def search(rate, e, H, p, pmax, r1s, r2s, u1s, u2s, dv1s, dv2s, levels_names, ncomp=12):
    n = N
    d = n // rate - 1
    t = n - e
    c = t - e // H
    J = j_bound(n, d, c)
    js = [j for j in range(J) if min(j, pmax) == p]
    if not js:
        return None
    cap = max(head_mass(n, e, d, c, j) for j in js)
    comps = []
    for r2 in r2s:
        for u2 in (u2s if p else (0,)):
            if u2 * p > r2:
                continue
            vmax2 = (sub(r2 * t, p * u2 * d) - 1) // d
            for dv in dv2s:
                v2 = vmax2 - dv
                if v2 < 2:
                    continue
                s2 = min_s(r2, v2, u2, p, n, d, t, c, hi=1 << 16)
                if s2 is not None:
                    comps.append((r2, v2, s2, u2))
    comps.sort(key=lambda x: x[2])
    comps = comps[:ncomp]
    best = None
    for r1 in r1s:
        for u1 in (u1s if p else (0,)):
            if u1 * p > r1:
                continue
            vmax1 = (sub(r1 * t, p * u1 * d) - 1) // d
            for dv in dv1s:
                v1 = vmax1 - dv
                if v1 < 2:
                    continue
                s1 = min_s(r1, v1, u1, p, n, d, t, c)
                if s1 is None:
                    continue
                prim = (r1, v1, s1, u1)
                for comp in comps:
                    L = max(H, v1 * comp[2] + comp[1] * s1)
                    if not lin_gap(n, d, t, comp[2], L):
                        continue
                    for name in levels_names:
                        if ANCHOR:
                            w, arg = table_max_anchored(n, d, t, c, prim, comp, p, L, LEVELS[name],
                                                        cap + s1, early=best[0] if best else None)
                        else:
                            w, arg = table_max(n, d, t, prim, comp, p, L, LEVELS[name], cap + s1,
                                               early=best[0] if best else None)
                        if w is None:
                            continue
                        if best is None or w < best[0]:
                            best = (w, prim, comp, name, L, arg, cap)
    return best


if __name__ == '__main__':
    if not 4 <= len(sys.argv) <= 7 or (len(sys.argv) == 7 and sys.argv[6] != 'anchor'):
        sys.exit('usage: optimize_mirror.py RATE E PMAX [HDIV [PS|all [anchor]]]')
    try:
        rate, e, pmax = int(sys.argv[1]), int(sys.argv[2]), int(sys.argv[3])
        hdiv = int(sys.argv[4]) if len(sys.argv) > 4 else 256
        ps = [int(x) for x in sys.argv[5].split(',')] if len(sys.argv) > 5 and sys.argv[5] != 'all' else list(range(pmax + 1))
    except ValueError:
        sys.exit('usage: optimize_mirror.py RATE E PMAX [HDIV [PS|all [anchor]]]')
    if pmax < 0:
        sys.exit('PMAX must be non-negative: a negative value searches no levels')
    if not ps or any(not 0 <= p <= pmax for p in ps):
        sys.exit('PS entries must be levels in 0..PMAX')
    if rate < 2 or rate & (rate - 1) or rate > N // 2 or not 0 < e < N or hdiv < 1:
        sys.exit('usage: optimize_mirror.py RATE E PMAX [HDIV [PS|all [anchor]]]')
    if len(sys.argv) > 6 and sys.argv[6] == 'anchor':
        ANCHOR = True
    n = N
    d = n // rate - 1
    t = n - e
    H = e // hdiv + 1
    rstar = e / (t * t / d - n)
    print(f'1/{rate} e={e:,} r*={rstar:.3f} H={H} c={t - e // H:,} J={j_bound(n, d, t - e // H)}',
          flush=True)
    worst = 0
    for p in ps:
        r1s = range(max(2, int(rstar) - 2), int(rstar) + 4)
        r2s = range(max(4, int(1.5 * rstar)), int(2.6 * rstar) + 2, 2)
        best = search(rate, e, H, p, pmax, r1s, r2s, (1, 2), (1, 2), (0, 1, 2), (0, 1),
                      ['A', 'B', 'C'])
        print(f'  p={p}: {best}  slack {BUDGET - best[0] if best else None}', flush=True)
        if best:
            worst = max(worst, best[0])
    print('overall', worst, 'slack', BUDGET - worst, flush=True)
