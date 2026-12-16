#!/usr/bin/env python3
"""Integer model of the improved two-surface accounting ("heads first, per-factor resultant").

Primary Q1 = (r1, b1, s1), companion Q2 = (r2, b2, s2), both vanishing on every selected
witness.  Every polynomial affine head with more than H >= max(s1, s2) labels divides both
surfaces; these j heads are charged by the head-union bound.  Every other label lies on the
content of Q1 (at most s1 labels) or on an irreducible factor f of its primitive part:
* f a head with at most H labels: cost H;
* f value-linear, not a head: at most rho * m_f labels (ratio test, rho = 21 or 17);
* f nonlinear, value degree b: at most b s2 + b2 m_f labels unless f divides Q2, in which case
  at most price(W1 - (l - b) d, s2 - j, b).
The m_f terms add up to at most max(rho, b2) * s1 in total.
"""
from math import comb
from lean_prices import sub, chain_price
from residual_model import N, BUDGET, surface_ok, min_scalar_degree, head_mass

RHO = {2: 21, 4: 17}


def ratio_ok(rate, t, d):
    r = RHO[rate] - 1
    return 4 * N <= r * (t - d)


def improved_table(rate, e, prim, comp, H, price, jmax=None, early=None):
    d = N // rate - 1
    t = N - e
    r1, b1, s1, _ = prim
    r2, b2, s2, _ = comp
    c = t - e // H
    assert H >= max(s1, s2)
    assert 3 * c > N + 2 * d
    assert ratio_ok(rate, t, d)
    W1 = r1 * t - 1
    fixed = s1 + max(RHO[rate], b2) * s1
    if jmax is None:
        jmax = b1
    worst, arg = 0, None
    for j in range(0, min(jmax, b1) + 1):
        base = head_mass(e, d, c, j) + fixed
        if base > BUDGET:
            return None, ('base', j)
        if base > worst:
            worst, arg = base, (j, 0, 0)
        for l in range(j + 1, b1 + 1):
            for b in range(1, l - j + 1):
                if b == 1:
                    cost = H
                else:
                    W = sub(W1, (l - b) * d)
                    cost = b * s2 + price(N, d, t, W, sub(s2, j), b)
                val = base + ((l - j) * cost + b - 1) // b
                if val > worst:
                    worst, arg = val, (j, l, b)
                    if early is not None and worst > early:
                        return worst, arg
    return worst, arg


def best_shapes(rate, e, r1s, r2s, levels_list, dv1=(0,), dv2=(0,), verbose=False):
    d = N // rate - 1
    t = N - e
    prices = [(lv, chain_price(lv)) for lv in levels_list]
    comps = []
    for r2 in r2s:
        vmax2 = (r2 * t - 1) // d
        for dv in dv2:
            v2 = vmax2 - dv
            s2 = min_scalar_degree(r2, v2, 0, 0, t, d, 0, hi=1 << 16)
            if s2 is not None:
                comps.append((r2, v2, s2, 0))
    comps.sort(key=lambda x: x[2])
    comps = comps[:10]
    best = None
    for r1 in r1s:
        vmax1 = (r1 * t - 1) // d
        for dv in dv1:
            v1 = vmax1 - dv
            s1 = min_scalar_degree(r1, v1, 0, 0, t, d, 0, hi=1 << 25)
            if s1 is None:
                continue
            prim = (r1, v1, s1, 0)
            for comp in comps:
                H = max(s1, comp[2])
                for lv, price in prices:
                    w, arg = improved_table(rate, e, prim, comp, H, price,
                                            early=best[0] if best else None)
                    if w is None:
                        continue
                    if best is None or w < best[0]:
                        best = (w, prim, comp, lv, arg)
                        if verbose:
                            print('   ', best, BUDGET - w, flush=True)
    return best


def parse_args(argv):
    """Parse ``<rate> <e[,e...]>`` or return None.

    The rate must be one RHO defines (2 or 4) and every e a plain
    decimal error count in ``0 < e < N`` with no repeats; anything
    else (missing/extra arguments, ``--help``, ``1_0`` spellings,
    oversized digit strings) is refused before any scan starts.
    """
    if len(argv) != 2:
        return None
    rate_s, es_s = argv
    if rate_s not in ("2", "4"):
        return None
    es = []
    for part in es_s.split(","):
        if (len(part) > 10 or not part.isascii() or not part.isdigit()
                or (len(part) > 1 and part.startswith("0"))):
            return None
        e = int(part)
        if not 0 < e < N or e in es:
            return None
        es.append(e)
    return int(rate_s), es


if __name__ == '__main__':
    import sys
    parsed = parse_args(sys.argv[1:])
    if parsed is None:
        sys.exit('usage: improved_model.py <rate: 2|4> <e[,e...]>')
    if not __debug__:
        sys.exit("Run with assertions enabled")
    rate, es = parsed
    levels_list = [[(1, 1), (6, 5), (12, 10), (24, 20)], [(1, 1), (4, 3), (8, 7), (16, 14)],
                   [(1, 1), (8, 7), (16, 14), (32, 28)]]
    for e in es:
        d = N // rate - 1
        t = N - e
        rstar = e / (t * t / d - N)
        r1s = range(int(rstar) + 1, int(rstar) + 6)
        r2s = range(int(1.6 * rstar), int(2.6 * rstar), 2)
        best = best_shapes(rate, e, r1s, r2s, levels_list, dv1=(0, 1, 2), dv2=(0, 1))
        print(f'1/{rate} e={e:,} r*={rstar:.2f}: {best}  slack {BUDGET - best[0] if best else None}',
              flush=True)
