#!/usr/bin/env python3
"""Frontier search for the conditioned pipeline, with the exact Lean mirror (mirror.py).

For one rate, error count e and conditioning level p, this searches
* primaries: order r1, drop u1 (p >= 1), value-degree drop dv1 below the largest admissible value;
* companions: the Pareto set in (scalar degree s2, value degree v2) over orders r2, drops u2 and
  value-degree drops dv2 (the table depends on a companion only through s2 and v2);
* polar ladders built for the companion degree m = s2: the largest admissible top level s1 with
  s1 (s1 - 1) < m, a few dense levels below it, then a geometric descent to (1, 1); every level
  uses the `a` minimizing h s / gap,
and reports the configuration with the smallest table maximum (labels).  Every reported
configuration has been checked against every hypothesis of the Lean theorem by `check_level`
(which uses the same functions as `mirror.check_window`).

usage:
  frontier_search.py RATE E P [--anchor] [--r1 19,20] [--r2 20:60] [--u2 0,1,2,3,4] [--dv2 8]
                     [--dv1 3] [--hdiv 256] [--pmax 6]
"""
import argparse
import os
import sys
from fractions import Fraction
from math import comb

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from mirror import (N, BUDGET, sub, shape_ok, head_mass, j_bound, lin_gap, cost,  # noqa: E402
                    cost_anchored)


def min_s(r, v, u, p, n, d, t, c, hi):
    """Least s (binary search, as optimize_mirror.min_s) with shape_ok; None if s = hi fails."""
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


def gap_of(s, a, n, d, t):
    return sub(sub(a * comb(s + 2, 2) * t, comb(a + 2, 3) * n), (s * (s + 1) * (s + 2) // 3) * d)


def best_a(s, n, d, t):
    """The a in [1, s] minimizing h s / gap with a positive Lean level guard gap."""
    best = None
    h = comb(s + 2, 2)
    for a in range(1, s + 1):
        if not (comb(a + 2, 3) * n + (s * (s + 1) * (s + 2) // 3) * d < a * h * t):
            continue
        g = gap_of(s, a, n, d, t)
        key = (h * s * 10 ** 30) // g
        if best is None or key < best[0]:
            best = (key, a)
    return None if best is None else best[1]


def ladders_for(m, n, d, t, smax=60):
    """Candidate ladders (outermost first) for companion scalar degree m."""
    A = {}
    for s in range(1, smax + 1):
        a = best_a(s, n, d, t)
        if a is not None:
            A[s] = a
    tops = [s for s in A if s * (s - 1) < m]
    if not tops:
        return {}
    s1 = max(tops)
    if s1 == 1:
        return {"dense1": [(1, 1)]}
    out = {}
    for k in (1, 2, 3):
        for rho in (0.5, 0.6, 0.7, 0.8):
            lv = [s1 - i for i in range(k) if s1 - i >= 2]
            x = lv[-1]
            while True:
                x = int(x * rho)
                if x < 2:
                    break
                lv.append(x)
            lv = [s for s in dict.fromkeys(lv) if s in A]
            out[f'top{s1}k{k}r{rho}'] = [(s, A[s]) for s in lv] + [(1, 1)]
    out[f'dense{s1}'] = [(s, A[s]) for s in range(s1, 1, -1) if s in A] + [(1, 1)]
    return out


def table_max(n, d, t, c, prim, comp, p, L, levels, base, anchored, early=None):
    """Exact Lean table (SecondPrimeWrittenFloors *_table): returns (max labels, argmax) or
    (None, first failing entry).  Entries are visited from the costly end for fast rejection."""
    if base > BUDGET:
        return None, ('base',)
    room = BUDGET - base
    worst, arg = base, None
    for l in range(prim[1], -1, -1):
        for b in range(l, 0, -1):
            if anchored:
                cst = cost_anchored(n, d, t, c, prim, comp, p, L, levels, l, b)
            else:
                cst = cost(n, d, t, prim, comp, p, L, levels, l, b)
            if l * cst > b * room:
                return None, (l, b)
            val = base + (l * cst + b - 1) // b
            if val > worst:
                worst, arg = val, (l, b)
                if early is not None and worst > early:
                    return worst, arg
    return worst, arg


def window_geometry(rate, e, hdiv):
    n = N
    if not 1 <= rate <= n // 2 or hdiv < 1 or not 0 <= e < n:
        raise ValueError(f'invalid degree, divisor, or error count for 1/{rate}, e={e}')
    d = n // rate - 1
    t = n - e
    H = e // hdiv + 1
    c = t - e // H
    if not (n + 2 * d < 3 * c and d < t and n * d < t * t):
        raise ValueError(f'window hypotheses fail for 1/{rate}, e={e}')
    J = j_bound(n, d, c)
    if J is None:
        raise ValueError(f'no head bound below 1000 for 1/{rate}, e={e}')
    return n, d, t, H, c, J


def window_params(rate, e, hdiv=256, pmax=6):
    n, d, t, H, c, J = window_geometry(rate, e, hdiv)
    caps = []
    for p in range(pmax + 1):
        js = [j for j in range(J) if min(j, pmax) == p]
        caps.append(max(head_mass(n, e, d, c, j) for j in js) if js else 0)
    return n, d, t, H, c, J, caps


def comp_pareto(n, d, t, c, p, r2s, u2s, dv2max, s_hi=1 << 20):
    found = {}
    for r2 in r2s:
        for u2 in (u2s if p else (0,)):
            if u2 * p > r2:
                continue
            vmax = (sub(r2 * t, p * u2 * d) - 1) // d
            for dv in range(dv2max + 1):
                v = vmax - dv
                if v < 2:
                    break
                s = min_s(r2, v, u2, p, n, d, t, c, s_hi)
                if s is None:
                    break
                if v not in found or s < found[v][2]:
                    found[v] = (r2, v, s, u2)
    pareto, best = [], None
    for v in sorted(found):
        if best is None or found[v][2] < best:
            best = found[v][2]
            pareto.append(found[v])
    return pareto


def prim_options(n, d, t, c, p, r1s, u1s, dv1max, s_hi=1 << 26):
    out = []
    for r1 in r1s:
        for u1 in (u1s if p else (0,)):
            if u1 * p > r1:
                continue
            vmax = (sub(r1 * t, p * u1 * d) - 1) // d
            for dv in range(dv1max + 1):
                v = vmax - dv
                if v < 2:
                    break
                s = min_s(r1, v, u1, p, n, d, t, c, s_hi)
                if s is not None:
                    out.append((r1, v, s, u1))
    return out


def check_level(rate, e, p, prim, comp, L, levels, anchored, hdiv=256, pmax=6):
    """Every hypothesis of the Lean pipeline at level p (as mirror.check_window); returns the
    table maximum or raises AssertionError."""
    n, d, t, H, c, J, caps = window_params(rate, e, hdiv, pmax)
    # Keep certificate validation active even under python -O.
    if not shape_ok(prim, n, d, t, c, p):
        raise AssertionError(('prim', p))
    if not shape_ok(comp, n, d, t, c, p):
        raise AssertionError(('comp', p))
    if L < H or prim[1] * comp[2] + comp[1] * prim[2] > L:
        raise AssertionError(('L', p))
    if not (1 <= comp[2] < L + 1 and lin_gap(n, d, t, comp[2], L)):
        raise AssertionError(('lingap', p))
    worst, arg = table_max(n, d, t, c, prim, comp, p, L, levels, caps[p] + prim[2], anchored)
    if worst is None:
        raise AssertionError(('table', p, arg))
    return worst, arg


def search(rate, e, p, r1s, u1s, dv1max, r2s, u2s, dv2max, anchored=False, hdiv=256, pmax=6,
           verbose=False):
    n, d, t, H, c, J, caps = window_params(rate, e, hdiv, pmax)
    base0 = caps[p]
    prims = prim_options(n, d, t, c, p, r1s, u1s, dv1max)
    comps = comp_pareto(n, d, t, c, p, r2s, u2s, dv2max)
    ladder_cache = {}
    best = None
    for prim in prims:
        base = base0 + prim[2]
        if base > BUDGET:
            continue
        for comp in comps:
            L = max(H, prim[1] * comp[2] + comp[1] * prim[2])
            if not (1 <= comp[2] < L + 1 and lin_gap(n, d, t, comp[2], L)):
                continue
            if prim[1] * L > BUDGET - base:
                continue
            m = comp[2]
            if m not in ladder_cache:
                ladder_cache[m] = ladders_for(m, n, d, t)
            for name, lv in ladder_cache[m].items():
                w, arg = table_max(n, d, t, c, prim, comp, p, L, lv, base, anchored,
                                   early=best[0] if best else None)
                if w is None:
                    continue
                if best is None or w < best[0] or (w == best[0] and len(lv) < len(best[4])):
                    best = (w, prim, comp, name, lv, L, arg)
                    if verbose:
                        print('   ', best, flush=True)
    if best is not None:
        w, arg = check_level(rate, e, p, best[1], best[2], best[5], best[4], anchored, hdiv, pmax)
        if w != best[0]:
            raise AssertionError(('table maximum', p, w, best[0]))
    return best, caps[p], J


def _plain_int(value: str) -> int:
    """Parse only a plain signed decimal integer spelling."""
    digits = value[1:] if value.startswith("-") else value
    if not digits or not digits.isascii() or not digits.isdigit():
        raise argparse.ArgumentTypeError(f"invalid plain integer value: {value!r}")
    return int(value)


def parse_range(sp):
    try:
        if ':' in sp:
            a, b = sp.split(':')
            values = range(_plain_int(a), _plain_int(b))
        else:
            values = [_plain_int(x) for x in sp.split(',')]
    except (ValueError, argparse.ArgumentTypeError):
        raise ValueError(f'invalid range {sp!r}: expected comma-separated '
                         'integers or a lo:hi range') from None
    if not values:
        raise ValueError(f'empty range {sp!r}: a reversed range searches nothing')
    if (values[0] if isinstance(values, range) else min(values)) < 0:
        raise ValueError(f'range {sp!r} has a negative entry')
    if not isinstance(values, range) and len(set(values)) != len(values):
        raise ValueError(f'range {sp!r} repeats an entry')
    return values


if __name__ == '__main__':
    ap = argparse.ArgumentParser()
    ap.add_argument('rate', type=_plain_int)
    ap.add_argument('e', type=str, help='comma-separated error counts')
    ap.add_argument('p', type=str, help='comma-separated levels, or all')
    ap.add_argument('--anchor', action='store_true')
    ap.add_argument('--r1', default=None)
    ap.add_argument('--u1', default='1')
    ap.add_argument('--dv1', type=_plain_int, default=2)
    ap.add_argument('--r2', default=None)
    ap.add_argument('--u2', default='0,1,2,3,4')
    ap.add_argument('--dv2', type=_plain_int, default=8)
    ap.add_argument('--hdiv', type=_plain_int, default=256)
    ap.add_argument('--pmax', type=_plain_int, default=6)
    ap.add_argument('-v', action='store_true')
    a = ap.parse_args()
    if a.rate < 1:
        ap.error('RATE must be positive: rate 0 divides by zero')
    if a.pmax < 0:
        ap.error('--pmax must be non-negative: a negative value searches no levels')
    if a.dv1 < 0 or a.dv2 < 0:
        ap.error('--dv1/--dv2 must be non-negative: a negative drop searches nothing')
    if a.hdiv < 1:
        ap.error('--hdiv must be positive: hdiv 0 divides by zero')
    try:
        u1s, u2s = parse_range(a.u1), parse_range(a.u2)
        explicit = [parse_range(spec) if spec is not None else None for spec in (a.r1, a.r2)]
        for values in explicit:
            if values is not None and 0 in values:
                ap.error('orders --r1/--r2 must be positive')
        errors = [_plain_int(x) for x in a.e.split(',')]
        levels = None if a.p == 'all' else [_plain_int(x) for x in a.p.split(',')]
    except (ValueError, argparse.ArgumentTypeError) as error:
        ap.error(str(error))
    if not errors or any(e < 0 for e in errors):
        ap.error('error counts must be non-negative')
    if len(set(errors)) != len(errors):
        ap.error('error counts must not repeat an earlier count')
    if levels is not None:
        if not levels or any(not 0 <= p <= a.pmax for p in levels):
            ap.error('levels must be in 0..--pmax')
        if len(set(levels)) != len(levels):
            ap.error('levels must not repeat an earlier level')
    try:
        windows = [window_geometry(a.rate, e, a.hdiv) for e in errors]
    except (ValueError, argparse.ArgumentTypeError) as error:
        ap.error(str(error))
    for e, (n, d, t, _, _, _) in zip(errors, windows):
        rstar = Fraction(e * d, t * t - n * d)
        r1s = explicit[0] or range(max(2, int(rstar) - 1), int(rstar) + 3)
        r2s = explicit[1] or range(max(1, int(6 * rstar / 5)), int(3 * rstar) + 2)
        ps = range(a.pmax + 1) if levels is None else levels
        for p in ps:
            best, cap, J = search(a.rate, e, p, r1s, u1s, a.dv1, r2s,
                                  u2s, a.dv2, a.anchor, a.hdiv, a.pmax, a.v)
            if best is None:
                print(f'1/{a.rate} e={e:,} r*={float(rstar):.4f} J={J} p={p} cap={cap:,}: NONE',
                      flush=True)
            else:
                w, prim, comp, name, lv, L, arg = best
                print(f'1/{a.rate} e={e:,} r*={float(rstar):.4f} J={J} p={p} cap={cap:,}: max {w:,} '
                      f'slack {BUDGET - w:,} prim {prim} comp {comp} L {L} at {arg} '
                      f'ladder {name} {lv}', flush=True)
