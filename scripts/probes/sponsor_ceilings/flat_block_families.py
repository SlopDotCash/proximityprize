#!/usr/bin/env python3
"""Flat block sub-families of the rate-1/2 one-anchor class at level 256.

The pair-node tree has levels 0..6 (top {64,192} at level 6).  Cut the levels into consecutive
segments; a segment [a, b] is a forest of complete binary blocks of depth b - a rooted at the
level-b nodes.  A flat family fixes, for each segment, a contribution C: every root-to-bottom
path inside every block of the segment sums to C.  Then every leaf sees the same total
sum C = 7, so every member has the constant leaf vector 7 at the anchor 1, and the count is
the coefficient [u^129] of a product of block polynomials (exact integers).

The top pair-node has weights TOP = (1, 1, 0) (64 reserved for the common roots).
"""

import argparse

if __name__ == "__main__":
    argparse.ArgumentParser(description=__doc__, allow_abbrev=False).parse_args()
from math import log2, comb
from functools import lru_cache
from itertools import product

T_SIZE = 129
W2 = (1, 2, 1)


def pmul(a, b, T=T_SIZE):
    n = min(len(a) + len(b) - 1, T + 1)
    out = [0] * n
    for i, x in enumerate(a):
        if not x:
            continue
        for j in range(min(len(b), n - i)):
            if b[j]:
                out[i + j] += x * b[j]
    return out


def padd(a, b):
    n = max(len(a), len(b))
    return [(a[i] if i < len(a) else 0) + (b[i] if i < len(b) else 0) for i in range(n)]


def ppow(a, e, T=T_SIZE):
    out = [1]
    base = a
    while e:
        if e & 1:
            out = pmul(out, base, T)
        base = pmul(base, base, T)
        e >>= 1
    return out


@lru_cache(None)
def block_poly(depth, C):
    """complete binary block of the given depth (depth 0 = single node); every root-to-bottom
    path sums to C.  Returns polynomial in u (number of chosen exponents)."""
    if C < 0:
        return ()
    if depth == 0:
        return tuple([0] * C + [W2[C]]) if C <= 2 else ()
    out = []
    for x in range(3):
        sub = block_poly(depth - 1, C - x)
        if not sub:
            continue
        sq = pmul(list(sub), list(sub))
        out = padd(out, [0] * x + [W2[x] * c for c in sq])
    return tuple(out)


def family(segments, Cs, top=(1, 1, 0)):
    """segments: list of (a, b) covering levels 0..5 (level 6 = top handled separately)."""
    poly = [1]
    for (a, b), C in zip(segments, Cs):
        nblocks = 2 ** (6 - b)  # number of level-b pair-nodes
        bp = block_poly(b - a, C)
        if not bp:
            return 0
        poly = pmul(poly, ppow(list(bp), nblocks))
    total = 0
    Ctot = sum(Cs)
    xt = 7 - Ctot
    if not (0 <= xt <= 2) or not top[xt]:
        return 0
    shifted = [0] * xt + [top[xt] * c for c in poly]
    return shifted[T_SIZE] if len(shifted) > T_SIZE else 0


def compositions(levels):
    """all ways to cut [0, levels-1] into consecutive segments."""
    if levels == 0:
        yield []
        return
    for first in range(1, levels + 1):
        for rest in compositions(levels - first):
            yield [first] + rest


if __name__ == "__main__":
    best = []
    for comp in compositions(6):  # levels 0..5
        segs = []
        lo = 0
        for ln in comp:
            segs.append((lo, lo + ln - 1))
            lo += ln
        for Cs in product(range(0, 8), repeat=len(segs)):
            if sum(Cs) > 7:
                continue
            v = family(segs, Cs)
            if v:
                best.append((v, segs, Cs))
    best.sort(reverse=True)
    for v, segs, Cs in best[:12]:
        print(f"2^{log2(v):.4f}  segments={segs}  C={Cs}")
