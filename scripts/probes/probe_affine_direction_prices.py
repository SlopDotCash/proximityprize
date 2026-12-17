#!/usr/bin/env python3
"""Exact five-agreement bound from projection geometry, parity and mixed incidences.

Run with python3 -B -m scripts.probes.probe_affine_direction_prices.
Only standard-library arithmetic and the earlier necessary profiles are used.
"""

import argparse
from collections import Counter
from itertools import combinations
from math import comb, gcd

if __package__:
    from .probe_mixed_line_prices import QDEN, profiles, require
    from .probe_affine_full_plane_kernel import four_hit_witness
else:
    from probe_mixed_line_prices import QDEN, profiles, require
    from probe_affine_full_plane_kernel import four_hit_witness

S = 7_000_000
A3, A4, BH, B44, B34, B33, C, T, Z = (
    373590,
    2700000,
    8036000,
    3626000,
    906290,
    162820,
    1991850,
    242340,
    29750000,
)


def exception(x, a, b, w):
    """Apply only to the four-line union, except for the twelve-site dual."""
    if w == 13 and b >= 11:
        return "thirteen"
    if w == 14 and b >= 13:
        return "fourteen"
    if w == 16 and b >= 18:
        return "sixteen"
    if x == 12 and b == 9 and a > 0:
        return "dual"
    return None


def tighten(x, a, b, w, e44, e34):
    if w == 16:
        e44 = min(e44, 2 * (4 * b - w) + 12)
    e34 = min(e34, 3 * a * ((x - 3) // 3))
    if 6 <= x < 20:
        for m in range((x - 1) // 3 + 1):
            price = max(
                [0]
                + [
                    (j - m) * ((x - 1 - 3 * j) // 2)
                    for j in range(m + 1, (x - 1) // 3 + 1)
                ]
            )
            e34 = min(e34, 3 * a * m + w * price)
    touched = min(3 * a, e34, w * ((x - 4) // 2))
    return e44, e34, touched


def plane_certificate():
    # The unique relevant four-site profile consists of a three-line plus one point.
    require(S * (3 * (QDEN // 29) + QDEN // 5) + QDEN * (A3 - C) > 0, "four-site price")
    seen = Counter()
    tight = set()
    for (x, d, a, b, w), q, (h, e44, e34, e33) in profiles():
        reason = exception(x, a, b, w)
        seen[reason] += 1
        if reason:
            continue
        e44, e34, touched = tighten(x, a, b, w, e44, e34)
        slack = S * q + QDEN * (
            A3 * a * (x - 3)
            + A4 * b * (x - 4)
            - S
            - BH * h
            - B44 * e44
            - B34 * e34
            - B33 * e33
            - C * a * (x % 2 == 0)
            - T * touched
        )
        if slack < 0:
            raise ArithmeticError(("plane", x, d, a, b, w, slack))
        if slack == 0:
            tight.add((x, d, a, b, w))
    require(sum(seen.values()) == 4186495, "raw profile census")
    require(
        tight == {(5, 2, 0, 0, 0), (5, 4, 0, 1, 4), (12, 4, 0, 9, 12)},
        ("tight planes", tight),
    )
    print("plane profiles", dict(seen), "tight", sorted(tight), flush=True)


def point_certificate():
    cases = {}
    for b in range(11):
        for a in range((31 - 3 * b) // 2 + 1):
            cost3 = (
                29 * A3 * a
                + 21 * A4 * b
                - 3
                * (
                    BH * max(0, b - 1)
                    + B44 * comb(b, 2)
                    + B34 * a * b
                    + B33 * comb(a, 2)
                    + T * a * (b > 0)
                )
                - C * a
            )
            cases[a, b] = cost3
    require(len(cases) == 96 and max(cases.values()) == 3 * Z, "point maximum")
    require({k for k, v in cases.items() if v == 3 * Z} == {(0, 3)}, "point equality")
    require(
        496 * S + 32 * Z == 632 * S and (32 * comb(3, 2)) % 36 != 0,
        "equality contradiction",
    )
    print("point profiles", len(cases), "only equality at (0,3)", flush=True)


def geometry_controls():
    # These tests supplement the characteristic-independent arguments in the note.
    tests = 0
    for p in (11, 13, 17, 19, 23, 29, 31, 37, 41, 43):
        for r in (3, 4):
            for rest in combinations(range(2, p), r - 2):
                group = (0, 1, *rest)
                dif = Counter((x - y) % p for x in group for y in group if y != x)
                if r == 4:
                    require(1 in dif.values(), ("unique difference", p, group))
                else:
                    high = {d for d, v in dif.items() if v >= 2}
                    require(not high or (len(high) == 2 and sum(high) == p), "opposite")
                tests += 1
    for p, group in [(5, (0, 1, 2, 3)), (7, (0, 1, 2, 4))]:
        dif = Counter((x - y) % p for x in group for y in group if y != x)
        require(min(dif.values()) >= 2, "small-characteristic control")
    # Projective plane of order three realizes the excluded 13-point profile.
    pts = (
        [(1, i, j) for i in range(3) for j in range(3)]
        + [(0, 1, i) for i in range(3)]
        + [(0, 0, 1)]
    )
    lines = [{x for x in pts if sum(a * b for a, b in zip(x, y)) % 3 == 0} for y in pts]
    require(
        len(pts) == len(lines) == 13 and all(len(line) == 4 for line in lines),
        "ternary plane",
    )
    require(
        all(len(l1 & l2) == 1 for l1, l2 in combinations(lines, 2)),
        "ternary intersections",
    )
    for p, order in [(3, 8), (5, 8), (7, 4)]:
        require(
            pow(p, order, 32) == 1 and all(pow(p, j, 32) != 1 for j in range(1, order)),
            "order",
        )
        require(
            all(
                not (631 * 2**128 <= p**j < 1128 * 2**128)
                for j in range(order, 257, order)
            )
            and p**256 > 1128 * 2**128,
            "smooth field sizes",
        )
    print(
        "difference controls",
        tests,
        "small characteristics and smooth orders checked",
        flush=True,
    )


def endpoint():
    p = 2527 * 2**126 + 1
    base = 3
    require(2527 == 7 * 19**2 and p // 2**128 == 631, "endpoint size")
    require(pow(base, p - 1, p) == 1, "Fermat test")
    for r in (2, 7, 19):
        require(
            gcd(pow(base, (p - 1) // r, p) - 1, p) == 1, "full order at every divisor"
        )
    root = pow(base, (p - 1) // 32, p)
    require(root == 1954069670061537279778233137763515642411, "named generator")
    require(pow(root, 16, p) == p - 1 and pow(root, 32, p) == 1, "endpoint order")
    print("certified prime", p, "base", base, flush=True)
    four_hit_witness(p, [pow(root, j, p) for j in range(32)])


if __name__ == "__main__":
    argparse.ArgumentParser(description=__doc__, allow_abbrev=False).parse_args()
    point_certificate()
    geometry_controls()
    endpoint()
    plane_certificate()
    print("PASS: integer cap 631 under the written geometric exclusions")
