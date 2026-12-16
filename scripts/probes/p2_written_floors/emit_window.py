#!/usr/bin/env python3
"""Search one full window with `frontier_search.search` and print it (a) as a Python literal for
`final_windows.py` and (b) as Lean definitions in the format of `SecondPrimeWrittenFloors.lean`.

usage: emit_window.py RATE E HDIV PREFIX [--anchor] [--r1 19,20] [--r2 24:50] [--u2 0,1,2,3,4]
                      [--dv2 8] [--dv1 2]
"""
import argparse
import os
import re
import sys

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from frontier_search import search, parse_range, window_params  # noqa: E402
from mirror import BUDGET, weight, check_window, check_window_anchored  # noqa: E402


def lean_list(lv):
    return '[' + ', '.join(f'({s}, {a})' for s, a in lv) + ']'


def _plain_int(value):
    """Parse only a plain signed decimal integer spelling."""
    digits = value[1:] if value.startswith("-") else value
    if not digits or not digits.isascii() or not digits.isdigit():
        raise argparse.ArgumentTypeError(f"invalid plain integer value: {value!r}")
    return int(value)


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument('rate', type=_plain_int)
    ap.add_argument('e', type=_plain_int)
    ap.add_argument('hdiv', type=_plain_int)
    ap.add_argument('prefix')
    ap.add_argument('--anchor', action='store_true')
    ap.add_argument('--r1', default='19,20')
    ap.add_argument('--u1', default='1')
    ap.add_argument('--dv1', type=_plain_int, default=2)
    ap.add_argument('--r2', default='24:50')
    ap.add_argument('--u2', default='0,1,2,3,4')
    ap.add_argument('--dv2', type=_plain_int, default=8)
    ap.add_argument('--pmax', type=_plain_int, default=6)
    a = ap.parse_args()
    if a.rate < 1:
        ap.error('RATE must be positive: rate 0 divides by zero and a negative rate has no J bound')
    if a.e < 0:
        ap.error('E must be non-negative: a negative error count makes H <= 0')
    if a.hdiv < 1:
        ap.error('HDIV must be positive: hdiv 0 divides by zero')
    if a.pmax < 0:
        ap.error('--pmax must be non-negative: a negative value searches no levels')
    if a.dv1 < 0 or a.dv2 < 0:
        ap.error('--dv1/--dv2 must be non-negative: a negative drop searches nothing')
    if not re.fullmatch(r"[A-Za-z_][A-Za-z0-9_']*", a.prefix):
        ap.error('PREFIX must be a Lean identifier: it is emitted verbatim '
                 'into definition names')
    for name, spec in (('--r1', a.r1), ('--u1', a.u1), ('--r2', a.r2), ('--u2', a.u2)):
        try:
            values = parse_range(spec)
        except ValueError as error:
            ap.error(str(error))
        if name in ("--r1", "--r2") and 0 in values:
            ap.error(f'{name} orders must be positive')
    rate, e, pmax = a.rate, a.e, a.pmax
    try:
        n, d, t, H, c, J, caps = window_params(rate, e, a.hdiv, pmax)
    except ValueError as error:
        ap.error(str(error))
    rows = []
    for p in range(pmax + 1):
        best, cap, _ = search(rate, e, p, parse_range(a.r1), parse_range(a.u1), a.dv1,
                              parse_range(a.r2), parse_range(a.u2), a.dv2, a.anchor, a.hdiv, pmax)
        if best is None:
            ap.error(f'no certificate found at level {p} in this search')
        rows.append(best)
        print(f'-- p={p}: max {best[0]:,} slack {BUDGET - best[0]:,} at {best[6]}', file=sys.stderr)
    prims = [r[1] for r in rows]
    comps = [r[2] for r in rows]
    Ls = [r[5] for r in rows]
    lvs = [r[4] for r in rows]
    chk = check_window_anchored if a.anchor else check_window
    overall, caps2, J2, c2, char = chk(rate, e, H, pmax, prims, comps, Ls, lvs, verbose=False)
    if (caps2, J2, c2) != (caps, J, c) or overall != max(row[0] for row in rows):
        ap.error("the independent window check disagrees with the search")
    print('# Python (final_windows.py)')
    print(f'dict(rate={rate}, e={e:_}, H={e:_} // {a.hdiv} + 1, pmax={pmax},')
    print(f'     prims={prims},')
    print(f'     comps={comps},')
    print(f'     Ls={Ls},')
    print(f'     levels={lvs})')
    print(f'# overall max {overall:,} slack {BUDGET - overall:,}; J={J}, c={c}, H={H}, '
          f'char bound {char}, caps {caps}')
    P = a.prefix
    print('\n-- Lean')
    print(f'def {P}Prim : ℕ → Shape')
    for p, k in enumerate(prims):
        pat = '_' if p == pmax else str(p)
        print(f'  | {pat} => ⟨{k[0]}, {k[1]}, {k[2]}, {k[3]}⟩')
    print(f'\ndef {P}Comp : ℕ → Shape')
    for p, k in enumerate(comps):
        pat = '_' if p == pmax else str(p)
        print(f'  | {pat} => ⟨{k[0]}, {k[1]}, {k[2]}, {k[3]}⟩')
    print(f'\ndef {P}L : ℕ → ℕ')
    for p, L in enumerate(Ls):
        pat = '_' if p == pmax else str(p)
        print(f'  | {pat} => {L}')
    print(f'\ndef {P}Levels : ℕ → List (ℕ × ℕ)')
    for p, lv in enumerate(lvs):
        pat = '_' if p == pmax else str(p)
        print(f'  | {pat} => {lean_list(lv)}')
    print(f'\ndef {P}Cap : ℕ → ℕ')
    for p, cp in enumerate(caps):
        pat = '_' if p == pmax else str(p)
        print(f'  | {pat} => {cp}')
    print(f'\n-- n={n} d={d} t={t} e={e} H={H} c={c} J={J} pmax={pmax} char={char}')
    print(f'-- weights: {[weight(k, t, d, p) for p, k in enumerate(prims)]}')


if __name__ == '__main__':
    main()
