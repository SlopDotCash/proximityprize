#!/usr/bin/env python3
"""Recompute discarded all-twos incidences with a size-parametrised counter (fixes global-size bug)."""

if __name__ == "__main__":
    import sys as _sys
    if len(_sys.argv) > 1:
        _sys.exit("usage: indep_discarded.py")

from functools import lru_cache
from collections import defaultdict
from itertools import combinations
from math import gcd
M = 128
def leaves_under(node):
    if node % 2:
        return [node]
    return leaves_under(node // 2) + leaves_under((M - node) // 2)
LEAF_INDEX = {l: i for i, l in enumerate(leaves_under(M // 4))}
def leaf_vec(s):
    node = min(s % M, (-s) % M)
    return [LEAF_INDEX[l] for l in leaves_under(node)]
def make_counter(banned_rel, SIZE):
    banned = frozenset(banned_rel)
    @lru_cache(None)
    def orient(node):
        return tuple(s for s in (node, M - node) if s not in banned)
    @lru_cache(None)
    def rec(node, rem):
        out = defaultdict(int)
        opts = orient(node)
        maxocc = min(len(opts), min(rem))
        for occ in range(maxocc + 1):
            contrib = [(0, 0)] if occ == 0 else ([(1, s) for s in opts] if occ == 1 else [(2, sum(opts))])
            if node % 2:
                if rem[0] != occ:
                    continue
                for c, s in contrib:
                    out[(c, s % (2 * M))] += 1
                continue
            r2 = tuple(x - occ for x in rem)
            h = len(r2) // 2
            left = rec(node // 2, r2[:h]); right = rec((M - node) // 2, r2[h:])
            for c, s in contrib:
                for (z1, e1), w1 in left.items():
                    if c + z1 > SIZE: continue
                    for (z2, e2), w2 in right.items():
                        z = c + z1 + z2
                        if z > SIZE: continue
                        out[(z, (s + e1 + e2) % (2 * M))] += w1 * w2
        return dict(out)
    def count(vec):
        return {e: w for (z, e), w in rec(M // 4, tuple(vec)).items() if z == SIZE}
    return count
def sig(roots_):
    v = [0] * 32
    for s in roots_:
        for i in leaf_vec(s):
            v[i] += 1
    return v
special = (16, 32, 48, 80, 96, 112)
counters = {sz: make_counter(set(range(0, M, 8)), sz) for sz in (13, 14, 15)}
for anchor in (8, 72):
    residue = (8 - 17 * anchor) % M
    lost = 0
    detail = []
    for size in (2, 3, 4):
        for Z in combinations(special, size):
            delta = sum(gcd(x, 128) - 8 for x in Z)
            if not (delta == 32 or (delta == 24 and size == 3)):
                continue
            rem = [2 - x for x in sig(Z)]
            if min(rem) < 0:
                continue
            hist = counters[17 - size](tuple(rem))
            part = sum(hist.get((e - sum(Z)) % 256, 0) for e in (residue, residue + M))
            lost += part
            detail.append((Z, part))
    print('anchor', anchor, 'residue', residue, 'discarded (both signs):', lost)
    print('   nonzero patterns:', [(z, p) for z, p in detail if p])
