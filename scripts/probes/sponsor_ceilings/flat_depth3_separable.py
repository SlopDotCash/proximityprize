#!/usr/bin/env python3
"""Depth-3 flat family (rate 1/2, level 256) with a SEPARABLE integer cost:
cost = sum over d-coordinates of tab[kind][|d|], kinds: 'c' (level-3 parent internal),
'g' (level-2 parent internal), 'rl' (lower root pair), 'ru' (upper root pair).
Grid search over small integer tables; exact N(D), |D|; gain g for both ranges."""

import argparse

if __name__ == "__main__":
    argparse.ArgumentParser(description=__doc__, allow_abbrev=False).parse_args()
import math, sys
from itertools import product
from flat_depth3_search import states

W2 = (1, 2, 1)
H = 2 ** 22
SIZE = 128


def block_poly_by(depth, C, cost_int):
    """dict root -> dict (cost, size) -> weight, with internal cost from the dtuple."""
    out = {}
    for (s, w, dt, r) in states(depth, C):
        c = cost_int(dt)
        d = out.setdefault(r, {})
        d[(c, s)] = d.get((c, s), 0) + w
    return out


def mul(a, b, MM):
    out = {}
    for (ca, sa), xa in a.items():
        for (cb, sb), xb in b.items():
            c, s = ca + cb, sa + sb
            if c <= MM and s <= SIZE:
                out[(c, s)] = out.get((c, s), 0) + xa * xb
    return out


def pair_poly(depth, C, cost_int, cost_root, MM):
    by = block_poly_by(depth, C, cost_int)
    out = {}
    for r1, p1 in by.items():
        for r2, p2 in by.items():
            cr = cost_root(abs(r1 - r2))
            prod_ = mul(p1, p2, MM)
            for (c, s), w in prod_.items():
                if c + cr <= MM:
                    out[(c + cr, s)] = out.get((c + cr, s), 0) + w
    return out


def run(tc, tg, trl, tru, MM=12):
    ci = lambda dt: tc[abs(dt[0])] + tg[abs(dt[1])] + tg[abs(dt[2])] if dt else 0
    low = pair_poly(3, 4, ci, lambda a: trl[a], MM)
    up = pair_poly(1, 2, lambda dt: 0, lambda a: tru[a], MM)
    tot = {(0, 0): 1}
    for _ in range(4):
        tot = mul(tot, low, MM)
    tot = mul(tot, up, MM)
    # |D|: per lower pair 7 coords: 2 'c', 4 'g', 1 'rl'; upper: 1 'ru'
    def coordpoly(t):
        return {0: 1, t[1]: 2 if t[1] != 0 else 3, t[2]: 2} if False else None
    # build generating polynomial in cost for the number of d-vectors
    def gp(t):
        p = {}
        for d in range(-2, 3):
            c = t[abs(d)]
            p[c] = p.get(c, 0) + 1
        return p
    def pmul(a, b):
        out = {}
        for x, u in a.items():
            for y, v in b.items():
                if x + y <= MM:
                    out[x + y] = out.get(x + y, 0) + u * v
        return out
    cnt = {0: 1}
    for _ in range(4):
        for t, mult in ((tc, 2), (tg, 4), (trl, 1)):
            for _ in range(mult):
                cnt = pmul(cnt, gp(t))
    cnt = pmul(cnt, gp(tru))
    res = {}
    for name, need in (("full", 256 * (2 ** 128 + 2 ** 125)), ("sub", 256 * (2 ** 127 + 2 ** 124))):
        N = nd = 0
        for m in range(MM + 1):
            N += tot.get((m, SIZE), 0)
            nd += cnt.get(m, 0)
            if N > need:
                res[name] = (m, N, nd, H // (2 * nd))
                break
    return res


best = {}
for tc1 in (1, 2):
    for tg1 in (1, 2):
        for trl1 in (1, 2):
            for tru1 in (1, 2):
                tabs = ((0, tc1, 2 * tc1 + 1), (0, tg1, 2 * tg1 + 1), (0, trl1, 2 * trl1 + 1), (0, tru1, 2 * tru1 + 1))
                r = run(*tabs)
                for name, v in r.items():
                    if name not in best or v[3] > best[name][0][3]:
                        best[name] = (v, tabs)
                print(tabs, {k: (v[0], round(math.log2(v[1]), 3), v[2], v[3]) for k, v in r.items()}, flush=True)
print("best", best)
