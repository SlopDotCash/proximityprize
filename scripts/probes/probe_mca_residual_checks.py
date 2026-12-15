#!/usr/bin/env python3
"""Replay the residual quotient inequalities by sums over homogeneous layers.

This also checks the supporting slope through the degree-six comparison and
tests the subtraction pitfall in truncated local rings over the rationals.
"""

import argparse

if __name__ == "__main__":
    argparse.ArgumentParser(description=__doc__, allow_abbrev=False).parse_args()

from fractions import Fraction as F
from functools import cache
from math import ceil
from unittest.mock import patch

import probe_mca_residual_quotient as q

assert __debug__
original_rank = q.rank
original_source = q.source
original_count = q.count


@cache
def rank(order, h, H):
    out = 0
    for index in range(max(0, order + h)):
        a = min(index, h)
        # The contributing initial forms are 0 <= i <= a with index-a+2i < order.
        length = max(0, min(a + 1, (order - index + a + 1) // 2))
        out += (H + 1 - index) * length * (order - index + a - length + 1)
    assert out == original_rank(order, h, H)
    return out


@cache
def prefixes(h, H):
    counts = [0]
    weights = [0]
    for index in range(30000):
        m = (1 + min(index, h)) * (H + 1 - index)
        counts.append(counts[-1] + m)
        weights.append(weights[-1] + index * m)
    return counts, weights


def count(w, h, H):
    z = prefixes(h, H)[0][ceil(2 * w)]
    assert z == original_count(w, h, H)
    return z


def source(w, h, H):
    if w <= 0:
        return 0
    counts, weights = prefixes(h, H)
    top = ceil(2 * w)
    value = counts[top] * w - F(weights[top], 2)
    assert value == original_source(w, h, H)
    return value


def tangent():
    r, t, h = 19078, 262, 10120
    lo = r * q.s
    hi = lo + 3 * t
    mid = lo + F(5 * t, 2)
    for j in [0, 1, 5, 6, 200]:

        def f(w, j=j):
            return source(w, h, q.H) - source(w - 3, h - 1, q.H - j)

        k = count(mid, h, q.H) - count(mid - 3, h - 1, q.H - j)
        pts = [lo, hi, mid] + [F(u, 2) for u in range(ceil(2 * lo), int(2 * hi) + 1)]
        # Piecewise affine difference: these are all possible interior knots.
        smallest = min(f(w) - f(mid) - k * (w - mid) for w in pts)
        assert smallest >= -6 * h * (6 * t + 2) * 3 * t
        print("tangent", j, len(pts), smallest)


def lengths(f, g, cut):
    piv = {}
    for poly in (f, g):
        for a in range(cut):
            for b in range(cut - a):
                row = {(i + a, j + b): F(c) for i, j, c in poly if i + j + a + b < cut}
                while row:
                    p = min(row)
                    if p not in piv:
                        piv[p] = row
                        break
                    ratio = row[p] / piv[p][p]
                    for k, v in piv[p].items():
                        row[k] = row.get(k, 0) - ratio * v
                        if not row[k]:
                            del row[k]
    return cut * (cut + 1) // 2 - len(piv)


def local_examples():
    for m in range(2, 7):
        den = [(1, m - 1, 1), (m + 1, 0, 1)]
        for e, want in ((m, m * (m + 1)), (m - 1, m * m - 1)):
            for cut in (2 * m + 3, 2 * m + 4):
                assert lengths([(0, e, -1)], den, cut) == want
    den = [(1, 1, 1), (3, 0, 1)]
    for e in (1, 2):
        assert lengths([(0, e, -1), (0, e + 4, 1)], den, 12) == 3 * e
    assert 6 - 2 > 3
    assert 2 + F(4, 3) < 4
    print("radial residual at the origin", 6, 3)


if __name__ == "__main__":
    local_examples()
    tangent()
    with (
        patch.object(q, "rank", rank),
        patch.object(q, "count", count),
        patch.object(q, "source", source),
    ):
        q.main()
    print("independent rank checks", rank.cache_info())
