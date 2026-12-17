#!/usr/bin/env python3
"""Finite checks for the longest-line argument in plane-long-matchings.md."""

from fractions import Fraction as F
from itertools import combinations, combinations_with_replacement
from math import comb

from probe_affine_line_pencils import plane_budget, profile_rows, require, upper


def profile_bounds():
    rare = []
    for x, d, a, w, e, budget in profile_rows():
        if d < 4:
            continue
        normalized = (32 - d) * (budget - upper(a, e)) / (x - d)
        if normalized <= 14:
            rare.append((x, d, a, w, e, normalized))
    require(
        rare
        == [
            (10, 4, 12, 9, 48, F(38, 3)),
            (10, 4, 12, 10, 48, F(38, 3)),
            (11, 4, 14, 11, 76, F(32, 5)),
            (11, 4, 15, 11, 75, F(17, 2)),
            (11, 5, 14, 11, 72, F(257, 20)),
            (11, 5, 15, 11, 75, F(121, 16)),
        ],
        rare,
    )
    print("Longest-line rows below fifteen", rare)
    for q, ceiling in [(2, 68), (3, 70)]:
        r = 14 - q
        best = max(
            sum(comb(d, 2) for d in a + b)
            for a in combinations_with_replacement(range(1, 4), 4)
            if sum(a) == r
            for b in combinations_with_replacement(range(1, 6), 7)
            if sum(b) == 2 * r + 3 * q
        )
        require(best == ceiling, ("direction degrees", q, best))
    require(4 * (plane_budget(11, 4, 14) - upper(14, 70)) == F(83, 5), "new price")
    print("Repriced (11,4,14)", F(83, 5))


def matching_obstruction():
    residual = [p for p in combinations(range(6), 2) if p[1] - p[0] not in (1, 5)]
    options = {m for m in combinations(residual, 3) if len(set(sum(m, ()))) == 6}
    opposite = ((0, 3), (1, 4), (2, 5))
    reference = ((0, 2), (1, 4), (3, 5))
    rotations = {
        tuple(sorted(tuple(sorted((i + s) % 6 for i in p)) for p in reference))
        for s in range(6)
    }
    require(options == {opposite} | rotations and len(options) == 4, options)
    triangles = {
        t
        for t in combinations(range(6), 3)
        if set(combinations(t, 2)) <= set(residual) - set(opposite)
    }
    require(triangles == {(0, 2, 4), (1, 3, 5)}, triangles)
    print("Residual matching options", sorted(options))


def chain():
    triangles = ((0, 1, 2), (0, 3, 4), (1, 5, 6))
    edges = sorted(
        set(combinations(range(7), 2))
        - {p for t in triangles for p in combinations(t, 2)}
    )
    options = [m for m in combinations(edges, 3) if len(set(sum(m, ()))) == 6]
    partitions = {
        p for p in combinations(options, 4) if set.union(*map(set, p)) == set(edges)
    }
    base = (
        ((0, 5), (2, 3), (4, 6)),
        ((0, 6), (2, 4), (3, 5)),
        ((1, 3), (2, 6), (4, 5)),
        ((1, 4), (2, 5), (3, 6)),
    )
    swap = {3: 4, 4: 3}
    other = tuple(
        sorted(
            tuple(sorted(tuple(sorted(swap.get(i, i) for i in edge)) for edge in m))
            for m in base
        )
    )
    require(partitions == {base, other}, partitions)
    require(
        not any(1128 <= 5**n // 2**128 <= 1412 for n in range(1, 62))
        and 5**61 // 2**128 > 1412,
        "characteristic five",
    )
    print(
        "Chain partitions",
        len(partitions),
        "characteristic five outside the budget range",
    )


if __name__ == "__main__":
    profile_bounds()
    matching_obstruction()
    chain()
