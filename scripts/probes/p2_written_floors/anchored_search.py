#!/usr/bin/env python3
"""Shape search for the anchored residual pipeline (head removal at H = e//256 + 1,
conditioned surfaces on p = min(j, pmax) chosen heads, anchored triangle for p >= 1)."""
import sys
from lean_prices import chain_price, anchored_level_price
from residual_model import N, BUDGET, min_scalar_degree, head_mass, lin_gap_ok
from optimize import table_max

CHAINS = {
    'A': [(1, 1), (6, 5), (12, 10), (24, 20)],
    'B': [(1, 1), (4, 3), (8, 7), (16, 14), (32, 28)],
    'C': [(1, 1), (8, 7), (16, 14), (32, 28)],
}


ANCHORS = True


def make_price(chain, pf, lossfix):
    def price(n, d, t, W, m, b):
        base = chain(n, d, t, W, m, b)
        if pf == 0 or not ANCHORS:
            return base
        an = anchored_level_price(chain, 1, 1, pf, lossfix, n, d, t, W, m, b)
        return min(base, an)
    return price


def search_p(rate, e, H, p, pmax, jmax, r1s, r2s, u1s, u2s, dv1s, dv2s, chains, ncomp=10):
    d = N // rate - 1
    t = N - e
    c = t - e // H
    js = [j for j in range(jmax + 1) if min(j, pmax) == p]
    if not js:
        return None
    head = max(head_mass(e, d, c, j) for j in js)
    pf = min(p, 2)
    lossfix = pf * (t - c)
    comps = []
    for r2 in r2s:
        for u2 in (u2s if p else (0,)):
            vmax2 = (r2 * t - p * u2 * d - 1) // d
            for dv in dv2s:
                v2 = vmax2 - dv
                if v2 < 2:
                    continue
                s2 = min_scalar_degree(r2, v2, u2, p, t, d, c, hi=1 << 16)
                if s2 is not None:
                    comps.append((r2, v2, s2, u2))
    comps.sort(key=lambda x: x[2])
    comps = comps[:ncomp]
    best = None
    for r1 in r1s:
        for u1 in (u1s if p else (0,)):
            vmax1 = (r1 * t - p * u1 * d - 1) // d
            for dv in dv1s:
                v1 = vmax1 - dv
                if v1 < 2:
                    continue
                s1 = min_scalar_degree(r1, v1, u1, p, t, d, c, hi=1 << 23)
                if s1 is None:
                    continue
                prim = (r1, v1, s1, u1)
                for comp in comps:
                    L = max(H, s1 * comp[1] + comp[2] * v1 + 1)
                    if not lin_gap_ok(comp[2], L, t, d):
                        continue
                    for name in chains:
                        price = make_price(chain_price(CHAINS[name]), pf, lossfix)
                        w, arg = table_max(e, d, prim, comp, p, L, head + s1, price,
                                           early=best[0] if best else None)
                        if best is None or w < best[0]:
                            best = (w, prim, comp, name, L, arg)
    return best


if __name__ == '__main__':
    if not 3 <= len(sys.argv) <= 5 or (len(sys.argv) == 5 and sys.argv[4] != 'noanchor'):
        sys.exit('usage: anchored_search.py RATE E [PMAX [noanchor]]')
    try:
        rate = int(sys.argv[1])
        e = int(sys.argv[2])
        pmax = int(sys.argv[3]) if len(sys.argv) > 3 else 6
    except ValueError:
        sys.exit('usage: anchored_search.py RATE E [PMAX [noanchor]]')
    if pmax < 0:
        sys.exit('PMAX must be non-negative: a negative value searches no levels')
    if len(sys.argv) > 4 and sys.argv[4] == 'noanchor':
        ANCHORS = False
    d = N // rate - 1
    t = N - e
    H = e // 256 + 1
    rstar = e / (t * t / d - N)
    print(f'1/{rate} e={e:,} r*={rstar:.3f} H={H}', flush=True)
    # j bound: primary at p = 0 has total degree < H, so removed heads divide it
    worst = 0
    jmax = None
    for p in range(pmax + 1):
        r1s = range(int(rstar) + 1 - (2 if p else 0), int(rstar) + 4)
        r2s = range(max(4, int(1.5 * rstar)), int(2.6 * rstar) + 2, 2)
        if jmax is None:
            jmax = 60
        best = search_p(rate, e, H, p, pmax, jmax, r1s, r2s, (1, 2, 3), (1, 2, 3), (0, 1, 2), (0, 1),
                        ['A', 'B', 'C'])
        if p == 0 and best:
            jmax = best[1][1]
            print('   jmax from p=0 primary value degree:', jmax, ' s1 =', best[1][2], '< H' if best[1][2] < H else '>= H !!')
        print(f'  p={p}: {best}  slack {BUDGET - best[0] if best else None}', flush=True)
        if best:
            worst = max(worst, best[0])
    print('overall', worst, BUDGET - worst)
