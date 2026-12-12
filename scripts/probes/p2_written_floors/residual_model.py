#!/usr/bin/env python3
"""Integer model of the head-removal + conditioned two-surface pipeline with Lean prices.

Pipeline (every step is meant to be kernel-checkable):
1. Remove every polynomial affine head carrying more than H bad labels.  Each removed head has
   joint core at least c = t - e // H (TwoSurfaceFactorAccounting.rich_head_core_ge); the removed
   labels are charged by the head-union bound polarHead(e, d, c, j).
2. For p = min(j, pmax) chosen removed heads build conditioned mixed-Hasse surfaces of shape
   (r, v, s, u): site order r - u * own(x), strict weight r t - p u d.  They vanish on every
   remaining section (each chosen core meets a remaining agreement set in at most d sites).
3. Two-surface factor accounting on the remaining labels: scalar-only factors cost s1, every
   value-linear factor costs at most L, every nonlinear factor at most
   max(L, price(W0 - 1 - (l - b) d, s2, b)) with the kernel-checked guarded polar price.
"""
import sys

if __name__ == '__main__' and len(sys.argv) > 1:
    print('usage: residual_model.py', file=sys.stderr)
    raise SystemExit(1)

from math import comb
from lean_prices import sub, min_guarded_price

N = 1 << 30
BUDGET = 1 << 31


def jets(s, r):
    return sum((r - i) * sub(s + 1, i) for i in range(r))


def cols(s, v, w, d):
    return sum(sub(s + 1, i) * sub(w, i * d) for i in range(v + 1))


def surface_ok(shape, p, t, d, core):
    """Count condition for a conditioned surface (r, v, s, u) with p chosen cores."""
    r, v, s, u = shape
    if not (0 < r <= s + 1 and u * p <= r):
        return False, 0
    w = r * t - p * u * d
    if w <= 0:
        return False, 0
    saving = jets(s, r) - jets(s, r - u)
    pair = u * u * (s + 1)
    for m in range(p + 1):
        if jets(s, r - u * m) + m * saving > jets(s, r) + comb(m, 2) * pair:
            return False, 0
    rows = N * jets(s, r) + comb(p, 2) * d * pair
    columns = cols(s, v, w, d) + p * core * saving
    return columns > rows, columns - rows


def min_scalar_degree(r, v, u, p, t, d, core, hi=1 << 24):
    """Least s with a positive conditioned count (None if none below hi)."""
    lo = max(r - 1, v)
    ok, _ = surface_ok((r, v, hi, u), p, t, d, core)
    if not ok:
        return None
    while lo < hi:
        mid = (lo + hi) // 2
        if surface_ok((r, v, mid, u), p, t, d, core)[0]:
            hi = mid
        else:
            lo = mid + 1
    return lo


BONFERRONI = True


def head_mass(e, d, c, j):
    if j < 3:
        return j * (e + 1)
    den = c + (j - 1) * d
    union = (j * c * c + den - 1) // den
    if BONFERRONI:
        union = max(union, sub(j * c, comb(j, 2) * d))
    return min(j * (e + 1), sub(j * N, (j - 1) * union))


def lin_gap_ok(s2, L, t, d):
    return s2 >= 1 and s2 < L + 1 and \
        (s2 * (L + 1 - s2) + 3 * (L + 1) * (s2 - 1)) * N < (L + 1) * (L + 1 - s2) * (t - d)


def residual_table_max(e, d, prim, comp, p, L, base, pairs):
    """Largest label count over all residual value-degree partitions, None if over budget."""
    t = N - e
    r1, v1, s1, u1 = prim
    s2 = comp[2]
    W0 = r1 * t - p * u1 * d
    worst = base
    if base > BUDGET:
        return None, None
    arg = None
    for l in range(1, v1 + 1):
        for b in range(1, l + 1):
            if b == 1:
                cost = L
            else:
                W = sub(W0 - 1, (l - b) * d)
                cost = max(L, min_guarded_price(pairs, N, d, t, W, s2, b))
            if l * cost > b * (BUDGET - base):
                return None, (l, b, cost)
            val = base + (l * cost + b - 1) // b
            if val > worst:
                worst, arg = val, (l, b)
    return worst, arg


def evaluate(rate, e, H, pmax, prims, comps, pairs, verbose=False, jbound=None):
    d = N // rate - 1
    t = N - e
    c = t - e // H
    if not 3 * c > N + 2 * d:
        return None, 'collinearity'
    if N * d >= t * t:
        return None, 'johnson'
    # bound on the number of removed heads
    if jbound is None:
        if prims[0][2] < H:
            jmax = prims[0][1]
        else:
            jmax = None
            for j in range(1, 200):
                den = c + (j - 1) * d
                if (j * c * c + den - 1) // den > N:
                    jmax = j - 1
                    break
    else:
        jmax = jbound
    overall = 0
    report = []
    for p in range(pmax + 1):
        prim, comp = prims[p], comps[p]
        ok1, sur1 = surface_ok(prim, p, t, d, c)
        ok2, sur2 = surface_ok(comp, p, t, d, c)
        if not (ok1 and ok2):
            return None, f'surface p={p} {ok1} {ok2}'
        s1, v1 = prim[2], prim[1]
        s2, v2 = comp[2], comp[1]
        L = max(H, s1 * v2 + s2 * v1 + 1)
        if not lin_gap_ok(s2, L, t, d):
            return None, f'lingap p={p}'
        js = [j for j in range(jmax + 1) if min(j, pmax) == p]
        if not js:
            continue
        head = max(head_mass(e, d, c, j) for j in js)
        base = head + s1
        worst, arg = residual_table_max(e, d, prim, comp, p, L, base, pairs)
        if worst is None:
            return None, f'table p={p} fails at {arg}'
        report.append((p, worst, arg, L, sur1, sur2))
        overall = max(overall, worst)
    if verbose:
        for row in report:
            print('  p=%d max=%s at %s L=%s surpluses=%s,%s' % row)
    return overall, report


if __name__ == '__main__':
    # Reproduce the half-core-weighted-jets shapes with the Lean (unanchored) polar prices.
    e = 310_285_000
    prims = [(26, 36 - p, s, int(p > 0)) for p, s in
             enumerate((227608, 209858, 195264, 183748, 175231, 169633, 166876))]
    comps = [(51, 72, 1355, 0), (51, 70, 1284, 2), (51, 68, 1229, 2), (53, 69, 1190, 2),
             (49, 65, 1164, 1), (49, 64, 1128, 1), (46, 59, 1097, 1)]
    H = e // 256 + 1
    for pairs in ([(16, 14)], [(1, 1)], [(16, 14), (1, 1)], [(16, 14), (1, 1), (8, 7), (24, 20)]):
        res = evaluate(2, e, H, 6, prims, comps, pairs, verbose=True)
        print(pairs, res[0] if res[0] else res)
