#!/usr/bin/env python3
"""Bisect the largest error count at which `frontier_search.search` certifies every level
p = 0..pmax (exact mirror).  Levels are tried hardest first and the first failure stops a probe.

usage: frontier_bisect.py RATE LO HI [--anchor] [--order 4,5,6,3,2,1,0] [--r1 19,20]
                          [--r2 24:50] [--u2 0,1,2,3,4] [--dv2 8] [--dv1 2]
LO must be feasible; HI must be infeasible.  Prints every probe and the final frontier.
"""
import argparse
import os
import sys

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from frontier_search import search, parse_range, window_geometry  # noqa: E402
from mirror import BUDGET  # noqa: E402


def feasible(rate, e, a, order, verbose=True):
    rows = {}
    for p in order:
        best, cap, J = search(rate, e, p, parse_range(a.r1), parse_range(a.u1), a.dv1,
                              parse_range(a.r2), parse_range(a.u2), a.dv2, a.anchor, a.hdiv,
                              a.pmax)
        if best is None:
            if verbose:
                print(f'  e={e:,} p={p}: NONE', flush=True)
            return False, rows
        rows[p] = best
        if verbose:
            print(f'  e={e:,} p={p}: max {best[0]:,} slack {BUDGET - best[0]:,} prim {best[1]} '
                  f'comp {best[2]} L {best[5]} at {best[6]} ladder {best[4]}', flush=True)
    return True, rows


def _plain_int(value):
    """Parse only a plain signed decimal integer spelling."""
    digits = value[1:] if value.startswith("-") else value
    if not digits or not digits.isascii() or not digits.isdigit():
        raise argparse.ArgumentTypeError(f"invalid plain integer value: {value!r}")
    return int(value)

if __name__ == '__main__':
    ap = argparse.ArgumentParser()
    ap.add_argument('rate', type=_plain_int)
    ap.add_argument('lo', type=_plain_int)
    ap.add_argument('hi', type=_plain_int)
    ap.add_argument('--anchor', action='store_true')
    ap.add_argument('--order', default='4,5,6,3,2,1,0')
    ap.add_argument('--r1', default='19,20')
    ap.add_argument('--u1', default='1')
    ap.add_argument('--dv1', type=_plain_int, default=2)
    ap.add_argument('--r2', default='24:50')
    ap.add_argument('--u2', default='0,1,2,3,4')
    ap.add_argument('--dv2', type=_plain_int, default=8)
    ap.add_argument('--hdiv', type=_plain_int, default=256)
    ap.add_argument('--pmax', type=_plain_int, default=6)
    a = ap.parse_args()
    if a.rate < 1:
        ap.error('RATE must be positive: rate 0 divides by zero')
    if a.pmax < 0:
        ap.error('--pmax must be non-negative: a negative value checks no levels')
    if a.lo < 0:
        ap.error('LO must be non-negative: it is an error count')
    if a.lo >= a.hi:
        ap.error('LO must be below HI: LO is feasible and HI is infeasible')
    if a.dv1 < 0 or a.dv2 < 0:
        ap.error('--dv1/--dv2 must be non-negative: a negative drop searches nothing')
    if a.hdiv < 1:
        ap.error('--hdiv must be positive: hdiv 0 divides by zero')
    try:
        order = [int(x) for x in a.order.split(',')]
    except ValueError:
        ap.error('--order must be comma-separated levels')
    if len(order) != a.pmax + 1 or any(v != i for i, v in enumerate(sorted(order))):
        ap.error('--order must list every level 0..--pmax exactly once: '
                 'a repeated level re-searches it and a missing level '
                 'bisects on a subset while claiming the full frontier')
    for name, spec in (('--r1', a.r1), ('--u1', a.u1), ('--r2', a.r2), ('--u2', a.u2)):
        try:
            values = parse_range(spec)
        except ValueError as error:
            ap.error(str(error))
        if name in ("--r1", "--r2") and 0 in values:
            ap.error(f'{name} orders must be positive')
    lo, hi = a.lo, a.hi
    try:
        window_geometry(a.rate, lo, a.hdiv)
        window_geometry(a.rate, hi, a.hdiv)
    except ValueError as error:
        ap.error(str(error))
    # Adjacent endpoints run no bisection steps. Verify the bracket even
    # then, before reporting a result or printing intermediate probes.
    if not feasible(a.rate, lo, a, order, verbose=False)[0]:
        ap.error("LO has no certificate in the requested search")
    if feasible(a.rate, hi, a, order, verbose=False)[0]:
        ap.error("HI has a certificate in the requested search")
    while hi - lo > 1:
        mid = (lo + hi) // 2
        try:
            ok, _ = feasible(a.rate, mid, a, order)
        except ValueError as error:
            ap.error(str(error))
        print(f'e={mid:,}: {"feasible" if ok else "infeasible"}', flush=True)
        if ok:
            lo = mid
        else:
            hi = mid
    ok, rows = feasible(a.rate, lo, a, range(a.pmax + 1))
    if not ok:
        ap.error("final level verification failed")
    print(f'frontier: certificate found at {lo:,}, none found at {hi:,} in this search',
          flush=True)
    print('final check at', lo, 'all levels:', ok, flush=True)
