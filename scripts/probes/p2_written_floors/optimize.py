#!/usr/bin/env python3
"""Per-conditioning-level shape search for the residual pipeline with Lean level prices.

For a rate, error count e, head threshold H and level p it searches primary/companion shapes
(r, v, s, u) with minimal s and reports the configuration minimizing the residual table maximum
(head mass + s1 + largest partition cost).  All arithmetic is exact.
"""
import sys
from math import comb
from lean_prices import sub, chain_price
from residual_model import (N, BUDGET, surface_ok, min_scalar_degree, head_mass, lin_gap_ok)


def table_max(e, d, prim, comp, p, L, base, price, early=None):
    t = N - e
    r1, v1, s1, u1 = prim
    s2 = comp[2]
    W0 = r1 * t - p * u1 * d
    worst, arg = base, None
    for l in range(1, v1 + 1):
        for b in range(1, l + 1):
            if b == 1:
                cost = L
            else:
                W = sub(W0 - 1, (l - b) * d)
                cost = max(L, price(N, d, t, W, s2, b))
            val = base + (l * cost + b - 1) // b
            if val > worst:
                worst, arg = val, (l, b)
                if early is not None and worst > early:
                    return worst, arg
    return worst, arg


def head_for_level(e, d, c, p, pmax, jmax):
    js = [j for j in range(jmax + 1) if min(j, pmax) == p]
    return max(head_mass(e, d, c, j) for j in js) if js else 0


def search_level(rate, e, H, p, pmax, jmax, levels_list, r1s, r2s, u1s, u2s, dv1=(0,), dv2=(0,),
                 verbose=False):
    d = N // rate - 1
    t = N - e
    c = t - e // H
    head = head_for_level(e, d, c, p, pmax, jmax)
    best = None
    prices = [(lv, chain_price(lv)) for lv in levels_list]
    comps = []
    for r2 in r2s:
        for u2 in (u2s if p else (0,)):
            vmax2 = (r2 * t - p * u2 * d - 1) // d
            for dv in dv2:
                v2 = vmax2 - dv
                if v2 < 1:
                    continue
                s2 = min_scalar_degree(r2, v2, u2, p, t, d, c, hi=1 << 16)
                if s2 is None:
                    continue
                comps.append((r2, v2, s2, u2))
    comps.sort(key=lambda x: x[2])
    comps = comps[:12]
    for r1 in r1s:
        for u1 in (u1s if p else (0,)):
            vmax1 = (r1 * t - p * u1 * d - 1) // d
            for dv in dv1:
                v1 = vmax1 - dv
                if v1 < 1:
                    continue
                s1 = min_scalar_degree(r1, v1, u1, p, t, d, c, hi=1 << 24)
                if s1 is None:
                    continue
                prim = (r1, v1, s1, u1)
                for comp in comps:
                    s2, v2 = comp[2], comp[1]
                    L = max(H, s1 * v2 + s2 * v1 + 1)
                    if not lin_gap_ok(s2, L, t, d):
                        continue
                    base = head + s1
                    for lv, price in prices:
                        early = best[0] if best else None
                        worst, arg = table_max(e, d, prim, comp, p, L, base, price, early)
                        if best is None or worst < best[0]:
                            best = (worst, prim, comp, lv, L, arg)
                            if verbose:
                                print('   ', best, flush=True)
    return best


if __name__ == '__main__':
    if len(sys.argv) > 4:
        sys.exit('usage: optimize.py [RATE [E [PMAX]]]')
    try:
        rate = int(sys.argv[1]) if len(sys.argv) > 1 else 2
        e = int(sys.argv[2]) if len(sys.argv) > 2 else 310_285_000
        pmax = int(sys.argv[3]) if len(sys.argv) > 3 else 6
    except ValueError:
        sys.exit('usage: optimize.py [RATE [E [PMAX]]]')
    if pmax < 0:
        sys.exit('PMAX must be non-negative: a negative value searches no levels')
    if rate < 2 or rate & (rate - 1) or rate > N // 2 or not 0 < e < N:
        sys.exit('usage: optimize.py [RATE [E [PMAX]]]')
    H = e // 256 + 1
    d = N // rate - 1
    levels_list = [[(1, 1), (16, 14)], [(1, 1), (4, 3), (8, 7), (16, 14)],
                   [(1, 1), (6, 5), (12, 10), (24, 20)]]
    for p in range(pmax + 1):
        best = search_level(rate, e, H, p, pmax, 36, levels_list,
                            r1s=range(24, 30), r2s=range(40, 60, 2), u1s=(1, 2), u2s=(1, 2),
                            dv1=(0, 1), dv2=(0, 1))
        print(f'p={p}: {best}  slack {BUDGET - best[0] if best else None}', flush=True)
