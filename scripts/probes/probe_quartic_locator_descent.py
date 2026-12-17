#!/usr/bin/env python3
"""Verify the affine-dimension-134 quartic count and its small matroid controls."""

import argparse
from collections import Counter
from itertools import combinations, product
from math import comb, factorial

BUDGET = 154095187621958656428822154526901524485
CEILING = 111272423642586774338761202641688198674


def check(ok, *evidence):
    if not ok:
        raise ArithmeticError(evidence)


def ordered(r, h):
    n, u = r - 1, h - 1
    return r * (n * n - max(n * u // 2, (u - 1) ** 2 + n - u + 1))


def slots(r, h):
    count = ordered(r, h)
    return 1 + r + comb(r, 2) + count // 6 + count * (r - h) // 24


def production():
    rows = []
    tests = 0
    for r in range(55, 80):
        s = 134 - r
        for a in range(r // 3 + 1):
            h = (r + a) // 2 + 3
            check(3 < h < r)
            # Saturate each admissible largest parallel class after contraction.
            for x in range(1, h - 1):
                y = min(x, h - 1 - x)
                n, rem = divmod(r - 1 - x, y)
                exact = (r - 1) ** 2 - x * x - n * y * y - rem * rem
                check(r * exact >= ordered(r, h), r, a, x)
                tests += 1
            fixed = (a + 1) * comb(139 - a, s) // comb(s + 2, 2)
            remaining = comb(148, r) // slots(r, h)
            rows.append((fixed + remaining, r, a, h, fixed, remaining))
    check(max(rows)[:3] == (CEILING, 72, 24) and CEILING < BUDGET)
    print("cells, extreme contractions", len(rows), tests)
    print("maximum, r, a, H, fixed, remaining", *max(rows))
    # Additional split-dependent bounds use the very same inequality.
    for w in range(10, 15):
        omitted = [
            r
            for r in range(55, 80)
            if max(
                (a + 1) * comb(139 - a, 134 - r) // comb(136 - r, 2)
                + comb(138 + w, r) // slots(r, (r + a) // 2 + 3)
                for a in range(r // 3 + 1)
            )
            >= BUDGET
        ]
        print("excess not excluded at", w, omitted)


def rank(rows, prime):
    pivots = {}
    for row in rows:
        v = list(row)
        for j, x in enumerate(v):
            if not x:
                continue
            if j not in pivots:
                pivots[j] = [(z * pow(x, -1, prime)) % prime for z in v]
                break
            v[:] = [(a - x * b) % prime for a, b in zip(v, pivots[j])]
    return len(pivots)


def small_controls():
    # Exhaust all simple binary matroids represented by subsets of PG(3,2).
    points = tuple(v for v in product(range(2), repeat=4) if any(v))
    support = list(range(len(points)))

    def mask(indices):
        return sum(1 << i for i in indices)

    flats = [
        mask(i for i, x in enumerate(points) if sum(u * v for u, v in zip(x, a)) % 2 == 0)
        for a in points
    ]
    independent = {
        size: [
            mask(indices)
            for indices in combinations(support, size)
            if rank((points[i] for i in indices), 2) == size
        ]
        for size in (3, 4)
    }
    census = Counter()
    for r in range(4, len(points) + 1):
        for indices in combinations(support, r):
            subset = mask(indices)
            h = max((f & subset).bit_count() for f in flats)
            if h == r:
                continue
            counts = {
                k: sum(1 for v in faces if v & subset == v) for k, faces in independent.items()
            }
            check(factorial(3) * counts[3] >= ordered(r, h), indices, counts)
            check(factorial(4) * counts[4] >= ordered(r, h) * (r - h), indices, counts)
            check(1 + r + comb(r, 2) + sum(counts.values()) >= slots(r, h), indices, counts)
            census[r] += 1
    check(census[4] == 840 and census[15] == 1, census)
    print("full-rank binary configurations", sum(census.values()), sorted(census.items()))


if __name__ == "__main__":
    argparse.ArgumentParser(description=__doc__, allow_abbrev=False).parse_args()
    production()
    small_controls()
