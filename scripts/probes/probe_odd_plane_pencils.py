#!/usr/bin/env python3
"""The near-equality and parity checks for the cap 1373 in odd-plane-pencils.md."""

import argparse
from fractions import Fraction as F
from itertools import combinations_with_replacement, product
from math import comb

from probe_affine_line_pencils import (
    C,
    digits,
    line_checks,
    near_shapes,
    price,
    profile_rows,
    require,
    target,
    upper,
)


def near_planes():
    long_count = short_count = 0
    active = set()
    other = set()
    for x, d, a, w, e, budget in profile_rows():
        slack = budget - upper(a, e)
        require(slack >= 0, (x, d, a, w, e))
        if d >= 4:
            # Use a globally longest line. Every plane in its pencil
            # has this same largest size d, at a cost per outside site.
            require(slack * (32 - d) > 2 * (x - d), ("long", x, d, a, w, e, slack))
            long_count += 1
            continue
        short_count += 1
        if a <= 1:
            if slack <= 2:
                other.add((x, a, slack))
            continue
        # The excluded eight-site Hesse pattern is inherited by any
        # subset, and a full 7-point Steiner system would be Fano.
        if (w, a) in {(7, 7), (8, 8), (9, 11), (9, 12)}:
            continue
        if (x, a) == (10, 13):
            continue
        if (x, a) == (9, 10):
            e = min(e, 36)
        if (x, a, w) == (10, 12, 10):
            e = min(e, 49)
        if budget - upper(a, e) > 2:
            continue
        for actual, ds, gap, opts in near_shapes(a, w, e, budget, limit=2):
            shapes = tuple(sorted(digits(t) for t in opts))
            require(w == x, ("coverage", x, a, w))
            active.add((x, a, actual, digits(ds), gap, shapes))
    require(other == {(4, 0, 0), (4, 1, 0), (5, 0, F(3, 2)), (5, 1, F(7, 4))}, other)
    require(
        active
        == {
            (5, 2, 1, "11112", F(1, 2), ("112",)),
            (6, 4, 6, "222222", F(1, 5), ("222",)),
            (7, 6, 15, "2223333", 0, ("233",)),
            (9, 10, 36, "333333444", F(3, 4), ("333", "334", "344", "444")),
        },
        active,
    )
    print(
        "Checked",
        long_count,
        "longest-line profiles and",
        short_count,
        "other profiles.",
    )
    for row in sorted(active):
        print("Active:", *row)
    return active


def line_shares(rows):
    # Each line gets b/a in addition to its old price. A covered site
    # pays C/d per line. Recover exactly the original total by summation.
    ordinary = {}
    for x, a, _, _, gap, opts in rows:
        for triple in opts:
            c = sum(map(int, triple)) - 3
            cost = price(c) + gap / a
            require(c > 0 and cost >= F(3 + c, 4), ("slope", triple, cost))
            if x < 7:
                ordinary[c] = cost
    require(ordinary == {1: 1, 3: F(3, 2)}, ordinary)
    for d in range(1, 16):
        require(C / d + F(d - 1, 4) >= F(29, 16), ("site", d))
    third = 3 * F(3, 4) + 3 * F(29, 16) - 7
    require(third == F(11, 16) and 3 * third > 2, "third plane")
    # With a degree-one site all active triples are 112.
    require(min(r - target(r) for r in range(43)) > 2, "no degree one")
    small = min(
        sum(ordinary[c] for c in parts) - target(sum(parts))
        for r in range(3)
        for parts in combinations_with_replacement(ordinary, r)
    )
    require(small == F(1, 4), "line outside large planes")


def incidence_totals():
    # u,v count disjoint seven- and nine-site planes. Every other
    # site needs at least two flags on lines outside those planes.
    possible = []
    for u, v in product(range(5), range(4)):
        left = 32 - 7 * u - 9 * v
        if left < 0 or 2 * left > 3 * 8:
            continue
        demands = (comb(7, 2) - 3 * 6) * u + (comb(9, 2) - 3 * 10) * v
        require(demands >= 9, ("odd pairs", u, v))
        possible.append((u, v, demands))
    # A plane with two triples paying for even one pair uses two
    # distinct costly lines, so there is at most one such plane.
    require(2 * F(11, 16) >= F(comb(5, 2) - 3 * 2, 4), "two-triple partner")
    require(F(3, 2) >= F(2, 4), "other five-site partner")
    print("Possible (seven, nine, odd pair demands) before parity:", possible)
    require(possible and min(d for _, _, d in possible) > 8, "parity contradiction")
    print("Every candidate needs more than eight quarter units. Integer cap: 1373.")


def main():
    argparse.ArgumentParser(description=__doc__, allow_abbrev=False).parse_args()
    line_checks()
    line_shares(near_planes())
    incidence_totals()


if __name__ == "__main__":
    main()
