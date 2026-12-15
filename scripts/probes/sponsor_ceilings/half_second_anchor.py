#!/usr/bin/env python3
"""Rate 1/2, level 256: one full anchor at 1 plus a partial anchor at -1.

Pair-node tree of mu_256 relative to the anchor 1 (exponent 0): the reflection pairs
{j, 256 - j}, j != 0, 128, form a complete binary tree of depth 6 headed by {64, 192}; the
children of {2c, 256 - 2c} are {c, 256 - c} and {128 - c, 128 + c}.  Write x_u in {0,1,2} for the
number of chosen exponents in the pair-node u.  The leaf vector at the anchor 1 is
e_0(l) = sum of x over the ancestors-or-self of l.  The anchor -1 (exponent 128) sees every
non-top pair-node through its sibling, so (given e_0) its leaf vector is fixed exactly by the
sibling differences d_C = x_C - x_sib(C) (antisymmetric on sibling pairs).

A sub-class = (d-field, parity of #{j < 128}); it has one locator value at -1 for each label
r = sum j mod 512.  This script computes exact counts

    N(D) = #{T : |T| = 129, e_0(T) = 7 on every leaf, d_P(T) in D_P for every sibling pair P}

for product sets D = prod D_P, with an optional reserved exponent rho for the common roots.
"""

import argparse

if __name__ == "__main__":
    argparse.ArgumentParser(description=__doc__, allow_abbrev=False).parse_args()
import sys
from math import log2
from functools import lru_cache

W2 = (1, 2, 1)
T_SIZE = 129
TARGET = 7
DEPTH = 6  # pair-node levels 0..6; top at level 6


def padd(a, b):
    n = max(len(a), len(b))
    out = [0] * n
    for i, x in enumerate(a):
        out[i] += x
    for i, x in enumerate(b):
        out[i] += x
    return out


def pmul(a, b, T=T_SIZE):
    if not a or not b:
        return []
    n = min(len(a) + len(b) - 1, T + 1)
    out = [0] * n
    for i, x in enumerate(a):
        if not x:
            continue
        for j in range(min(len(b), n - i)):
            y = b[j]
            if y:
                out[i + j] += x * y
    return out


def pshift(a, k, w=1, T=T_SIZE):
    out = [0] * min(len(a) + k, T + 1)
    for i, x in enumerate(a):
        if i + k <= T:
            out[i + k] += w * x
    return out


# nodes are identified by (level, index) with index in [0, 2^(DEPTH-level)); children of
# (v, i) are (v-1, 2i) and (v-1, 2i+1).  A "sibling pair" is identified by its parent (v, i).
def count(dsets, leaf_weights=None, top_weights=W2):
    """dsets: dict parent -> allowed set of d = x_left - x_right for its two children
    (default {0}).  leaf_weights: dict (0, i) -> weight tuple (default W2)."""
    leaf_weights = leaf_weights or {}

    @lru_cache(None)
    def sub(v, i, lam):
        # node (v, i) whose path sum including itself is lam: polynomial in u
        if lam > TARGET:
            return ()
        if v == 0:
            return (1,) if lam == TARGET else ()
        allowed = dsets.get((v, i), {0})
        out = []
        wl = leaf_weights.get((v - 1, 2 * i), W2) if v == 1 else W2
        wr = leaf_weights.get((v - 1, 2 * i + 1), W2) if v == 1 else W2
        for x1 in range(3):
            if not wl[x1]:
                continue
            for x2 in range(3):
                if not wr[x2] or (x1 - x2) not in allowed:
                    continue
                a = sub(v - 1, 2 * i, lam + x1)
                if not a:
                    continue
                b = sub(v - 1, 2 * i + 1, lam + x2)
                if not b:
                    continue
                out = padd(out, pshift(pmul(list(a), list(b)), x1 + x2, wl[x1] * wr[x2]))
        return tuple(out)

    out = []
    for x, w in enumerate(top_weights):
        if w:
            s = sub(DEPTH, 0, x)
            if s:
                out = padd(out, pshift(list(s), x, w))
    return out[T_SIZE] if len(out) > T_SIZE else 0


def all_parents():
    return [(v, i) for v in range(1, DEPTH + 1) for i in range(2 ** (DEPTH - v))]


if __name__ == "__main__":
    full = {p: {-2, -1, 0, 1, 2} for p in all_parents()}
    tot = count(full)
    print(f"one-anchor uniform-7 class (unsigned): {tot}  2^{log2(tot):.4f}")
    n0 = count({})
    print(f"d = 0 (two anchors +-1 uniform):       {n0}  2^{log2(n0):.4f}")
    # single nonzero d at one sibling pair, by level
    for v in range(1, DEPTH + 1):
        p = (v, 0)
        for dv in (1, 2):
            c = count({p: {dv}})
            print(f"  single d={dv} at parent level {v}: ratio {c / n0:.5f}")
    sys.stdout.flush()
    # product sets: allow {-1,0,1} on all sibling pairs at the given levels
    for levels in ((1,), (2,), (1, 2), (3,), (1, 2, 3), (4, 5, 6), (5, 6), (6,)):
        ds = {p: {-1, 0, 1} for p in all_parents() if p[0] in levels}
        c = count(ds)
        nd = 3 ** len(ds)
        print(f"levels {levels}: {len(ds)} pairs, |D|=3^{len(ds)}, N=2^{log2(c):.3f}, "
              f"N/n0=2^{log2(c / n0):.3f}")
