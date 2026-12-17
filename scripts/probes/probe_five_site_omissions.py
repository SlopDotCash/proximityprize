#!/usr/bin/env python3
"""Five-site omissions at the half-rate predecessor, combined dimension 134.

See five-site-omissions.md for the extraction of disjoint support classes
and the two lower bounds on the number of independent five-sets.
"""

import argparse
from itertools import combinations
from math import comb

BUDGET = 154095187621958656428822154526901524485
CEILING = 134898841801341036202578605942041306932


def counts(r, f, h):
    """Uniform lower bounds given the two flat sizes. Use integer floors."""
    assert 3 <= f < h < r
    n, v = r - f, h - f
    four = comb(r, 3) * (r - f) // 4
    greedy = four * (r - h) // 5
    outside = comb(n, 3) * max(0, n - f) // 4
    pairs = n * (n - v) // 2
    triples = comb(n, 3) - n * comb(v - 1, 2) // 3
    quads = max(0, outside - n * comb(v - 1, 3) // 4)
    mixed = (
        comb(f, 3) * pairs
        + comb(f - 1, 2) * triples
        + (f - 2) * quads
        + outside * max(0, n - h) // 5
    )
    return four, greedy, mixed


def binary_rank(mask):
    """Represent the 16 points of affine four-space as columns (1,x)."""
    pivots = {}
    while mask:
        bit = mask & -mask
        mask -= bit
        x = 16 + bit.bit_length() - 1
        while x:
            i = x.bit_length()
            if i not in pivots:
                pivots[i] = x
                break
            x ^= pivots[i]
    return len(pivots)


def binary_control():
    """Check every spanning subset, including configurations with large flats."""
    size = 1 << 16
    rank = [binary_rank(mask) for mask in range(size)]
    number = []
    flats = []
    for j in (4, 5):
        num = [int(rank[mask] == j and mask.bit_count() == j) for mask in range(size)]
        flat = [mask.bit_count() if rank[mask] < j else 0 for mask in range(size)]
        for i in range(16):
            bit = 1 << i
            for mask in range(size):
                if mask & bit:
                    num[mask] += num[mask ^ bit]
                    flat[mask] = max(flat[mask], flat[mask ^ bit])
        number.append(num)
        flats.append(flat)

    tested = 0
    sharp = 0
    for mask, d in enumerate(rank):
        if d < 5:
            continue
        r = mask.bit_count()
        f, h = (row[mask] for row in flats)
        four, greedy, mixed = counts(r, f, h)
        assert four <= number[0][mask]
        assert max(greedy, mixed) <= number[1][mask]
        sharp += int(mixed > greedy)
        tested += 1
    print("binary configurations", tested, "strict improvements", sharp)
    assert tested and sharp


def support_control():
    """Check the charge for every disjoint partition of a small support."""
    checked = 0
    for size in range(2, 17):
        for num in range(1, size + 1):
            for cuts in combinations(range(1, size), num - 1):
                sizes = [b - a for a, b in zip((0,) + cuts, cuts + (size,))]
                if num == 1:
                    continue
                # P(y) need not be subadditive. Only positivity is used.
                prices = [comb(60 - size + x, 17) for x in sizes]
                assert sum(prices) <= max(
                    (size - x + 1) * p for x, p in zip(sizes, prices)
                )
                checked += 1
    print("support partitions", checked)


def production():
    cells = 0
    worst = (0,)
    rows = 0
    for r in range(55, 80):
        s = 134 - r
        threshold = next(
            k for k in range(20) if comb(140 + k, s) > BUDGET * comb(s + 3, 3)
        )
        assert threshold >= 7
        for k in range(threshold, 11):
            rows += 1
            w = 23 - k
            assert w >= 13
            cut = (r + k) // 2
            h = r + k + 3 - cut - 1
            fixed = max(
                (y + 1) * comb(140 + k - y, s) // comb(s + 3, 3)
                for y in range(k - 1, cut + 1)
            )
            assert fixed == k * comb(141, s) // comb(s + 3, 3)
            for f in range(3, h):
                cells += 1
                four, greedy, mixed = counts(r, f, h)
                independent = (
                    sum(comb(r, j) for j in range(4)) + four + max(greedy, mixed)
                )
                ordinary = comb(139 + w, r) // independent
                assert fixed + ordinary <= CEILING < BUDGET
                worst = max(worst, (fixed + ordinary, r, k, f, fixed, independent))
    print("rows", rows, "cells", cells, "worst", worst)
    assert worst[:4] == (CEILING, 69, 8, 6)


if __name__ == "__main__":
    argparse.ArgumentParser(description=__doc__, allow_abbrev=False).parse_args()
    if not __debug__:
        raise SystemExit("Run with assertions enabled.")
    binary_control()
    support_control()
    production()
