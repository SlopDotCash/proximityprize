#!/usr/bin/env python3
"""Rate 1/2, level 256: how much does a partial anchor at -1 buy on top of the full anchor at 1?

Family: T subset of Z/256 minus {0 (anchor 1), 128 (anchor -1), 64 (common roots)}, |T| = 129,
leaf vector at the anchor 1 constant 7 (one value of L_T(1) per label r = sum j mod 512).
Within it, the locator value at -1 is fixed by (d, parity, r), where d is the field of sibling
differences d_P = x_left - x_right (one per internal pair-node P of level >= 2; at level 1 the
uniform target forces d = 0).  Weighted Hamming balls
    D_m = { d : sum_P cost(d_P) <= m },  cost(0) = 0, cost(+-1) = 1, cost(+-2) = 2,
are counted exactly by one dynamic program with a cost counter.

For each m the script prints
    N(D_m)  = #{T : e_0(T) = 7, d(T) in D_m}          (all labels together),
    |D_m|   = number of d-fields of cost <= m with nonzero count,
    K       = 2 |D_m| slot values at -1 per label class (two parities),
    the requirement N(D_m) > 512 * (2^128 - 1)       (pigeonhole over r mod 512),
    g       = floor(2^22 / K), and the resulting list error count 125 h + 1 - g.
All integers are exact (Python big integers).
"""

import argparse

if __name__ == "__main__":
    argparse.ArgumentParser(description=__doc__, allow_abbrev=False).parse_args()
from math import log2
from functools import lru_cache

T_SIZE = 129
TARGET = 7
DEPTH = 6       # pair-node levels 0..6, top {64, 192} at level 6
H = 2 ** 22
TOP_WEIGHTS = (1, 1, 0)   # 64 reserved for the roots: only 192 available in the top pair
MMAX = 12


def conv(a, b):
    """a, b: dict (cost, size) -> count; truncated at size T_SIZE and cost MMAX."""
    out = {}
    for (ca, sa), xa in a.items():
        for (cb, sb), xb in b.items():
            c, s = ca + cb, sa + sb
            if c <= MMAX and s <= T_SIZE:
                out[(c, s)] = out.get((c, s), 0) + xa * xb
    return out


def add_into(acc, a, dc, ds, w):
    for (c, s), x in a.items():
        c2, s2 = c + dc, s + ds
        if c2 <= MMAX and s2 <= T_SIZE:
            acc[(c2, s2)] = acc.get((c2, s2), 0) + w * x


W2 = (1, 2, 1)


@lru_cache(None)
def sub(v, lam):
    """node at level v with path sum lam (including itself): dict (cost, size) -> count."""
    if lam > TARGET:
        return {}
    if v == 0:
        return {(0, 0): 1} if lam == TARGET else {}
    out = {}
    for x1 in range(3):
        a = sub(v - 1, lam + x1)
        if not a:
            continue
        for x2 in range(3):
            b = sub(v - 1, lam + x2)
            if not b:
                continue
            d = abs(x1 - x2)
            if v == 1 and d != 0:
                continue  # leaves under one parent: forced equal (target constant)
            cost = d if v >= 2 else 0
            add_into(out, conv(a, b), cost, x1 + x2, W2[x1] * W2[x2])
    return out


@lru_cache(None)
def fields(v, lam):
    """number of distinct d-fields of each cost realised in the subtree (upper bound)."""
    return None


def count_fields(m):
    """|D_m| upper bound: d-fields on the 31 pairs with parent level >= 2 and cost <= m."""
    pairs = sum(2 ** (DEPTH - v) for v in range(2, DEPTH + 1))  # 16+8+4+2+1 = 31
    # generating function per pair: 1 + 2z + 2z^2 (d = 0, +-1, +-2)
    poly = [1]
    for _ in range(pairs):
        new = [0] * (len(poly) + 2)
        for i, c in enumerate(poly):
            new[i] += c
            new[i + 1] += 2 * c
            new[i + 2] += 2 * c
        poly = new
    return sum(poly[: m + 1]), pairs


def main():
    tot = {}
    for x, w in enumerate(TOP_WEIGHTS):
        if w:
            add_into(tot, sub(DEPTH, x), 0, x, w)
    by_cost = [0] * (MMAX + 1)
    for (c, s), val in tot.items():
        if s == T_SIZE:
            by_cost[c] += val
    full = sum(by_cost)
    need = 512 * (2 ** 128 - 1)
    print(f"class e0=7, |T|=129, reserved {{0,128,64}}: 2^{log2(full):.4f} (cost<={MMAX} part)")
    print(f"need > 512*(2^128-1) = 2^{log2(need):.4f}")
    cum = 0
    for m in range(MMAX + 1):
        cum += by_cost[m]
        nd, pairs = count_fields(m)
        K = 2 * nd
        g = H // K
        ok = cum > need
        print(f"m={m:2d}: N(D_m)=2^{log2(cum):.4f} |D_m|<={nd} K={K} g={g} "
              f"{'OK' if ok else '--'} errors={125 * H + 1 - g if ok and g > 0 else '-'}")


if __name__ == "__main__":
    main()
