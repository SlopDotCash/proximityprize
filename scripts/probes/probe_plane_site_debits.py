#!/usr/bin/env python3
"""Exact local data and integer check for the four-unit plane deficit."""

import argparse
from fractions import Fraction as F
from itertools import product

from probe_affine_line_pencils import (
    C,
    digits,
    line_checks,
    near_shapes,
    price,
    profile_rows,
    require,
    upper,
)

ORDINARY = {
    (4, 0): 0,
    (4, 1): 0,
    (5, 0): F(3, 2),
    (5, 1): F(7, 4),
    (5, 2): F(1, 2),
    (6, 4): F(1, 5),
    (7, 6): 0,
    (9, 10): F(3, 4),
}


def local_table():
    profiles = 0
    longest = None
    bounds = {}
    ordinary = set()
    counts = set()
    for x, d, a, w, e, budget in profile_rows():
        profiles += 1
        slack = budget - upper(a, e)
        require(slack >= 0, ("surplus", x, d, a, w, e))
        if d >= 4:
            bill = slack * (32 - d) / (x - d)
            longest = bill if longest is None else min(longest, bill)
            continue
        if (w, a) in {(7, 7), (8, 8), (9, 11), (9, 12)} or (x, a) == (10, 13):
            continue
        if (x, a) == (9, 10):
            e = min(e, 36)
        if (x, a, w) == (10, 12, 10):
            e = min(e, 49)
        if budget - upper(a, e) > 4:
            continue
        if a <= 1:
            shapes = [(0, (), budget, set())]
        else:
            shapes = near_shapes(a, w, e, budget, limit=4)
        for actual, degrees, gap, opts in shapes:
            key = x, a
            if key in ORDINARY:
                require(gap == ORDINARY[key], ("ordinary", key, gap))
                if a >= 2:
                    require(w == x, ("coverage", x, a, w))
                    tags = tuple(sorted(map(digits, opts)))
                    ordinary.add((x, digits(degrees), tags))
                continue
            require(x <= 13 and gap >= F(43, 20), ("exception", key, gap))
            bounds[key] = min(gap, bounds.get(key, gap))
            for q in opts:
                c = sum(q) - 3
                if c:
                    counts.add(c)
                    require(1 <= c <= 15, (key, actual, c))
                    require(c > 1 or gap >= F(7, 2), (key, actual, gap, c))
    require(profiles == 218604 and longest == F(32, 5), ("profiles", profiles, longest))
    require(
        ordinary
        == {
            (5, "11112", ("112",)),
            (6, "222222", ("222",)),
            (7, "2223333", ("233",)),
            (9, "333333444", ("333", "334", "344", "444")),
        },
        ordinary,
    )
    require(
        bounds
        == {
            (6, 0): 4,
            (6, 2): F(7, 2),
            (6, 3): F(11, 5),
            (7, 5): F(5, 2),
            (8, 7): F(13, 6),
            (9, 9): F(11, 3),
            (11, 16): F(43, 20),
            (13, 26): F(9, 4),
        },
        bounds,
    )
    print("Profiles:", profiles, "long pencil minimum:", longest)
    print(
        "Exceptional plane lower bounds:",
        [(x, a, str(b)) for (x, a), b in sorted(bounds.items())],
    )
    print("Positive exceptional counts:", sorted(counts))


def site_prices():
    for d in range(1, 16):
        cost = C / d + F(d - 1, 2) - F(7, 3)
        require(cost >= F(1, 12) and d * cost >= F(1, 4), ("incidence", d))
        require((d * cost == F(1, 4)) == (d == 3), ("equality", d))
        require(C / d + F(d - 1, 4) >= F(29, 16), ("star", d))
    require(price(1) >= F(1, 2) and price(3) + F(1, 20) >= F(3, 2), "outside")
    for c in range(1, 16):
        loss = F(1, 4) if c == 1 else F(3, 20)
        require(price(c) + loss >= F(3 + c, 4), ("exception", c))
    for c, share in [(1, F(1, 4)), (3, F(1, 20)), (5, 0)] + [
        (c, F(3, 40)) for c in range(6, 10)
    ]:
        extra = F(1, 24) if c >= 5 else 0
        require(price(c) + share >= F(3 + c, 4) + extra, ("large", c))
    large = 3 * F(3, 4) + F(1, 24) + 3 * F(29, 16) - 7
    require(large == F(35, 48) and 6 * large > 4, "costly lines")
    require(F(43, 20) + 4 * (large - F(1, 4)) > 4, "overlap with exception")


def incidence():
    # Stars on a shared triple. Distinct lines through different
    # sites of this triple cannot coincide off the triple.
    high = [
        q for q in product((2, 3, 4), repeat=3) if min(q) >= 3 or sorted(q) == [2, 3, 3]
    ]
    forced = min(
        sum((a - 1) * (b >= 3) + (b - 1) * (a >= 3) for a, b in zip(s, t))
        for s, t in product(high, repeat=2)
    )
    require(forced == 6, forced)
    equality = []
    for u, v in product(range(5), range(4)):
        free = 32 - 7 * u - 9 * v
        # No shared sites, at most one exceptional plane of size <= 13.
        if free >= 0:
            for t in range(u + v + 1):
                outside = max(0, free - 13 + 2 * t)
                units = outside + 3 * u + 9 * v - t
                require(4 * F(43, 20) + units > 16, ("exception", u, v, t))
            units = free + 3 * u + 9 * v
            require(units >= 16, ("disjoint", u, v))
            if units == 16:
                equality.append((u, v, free))
        # Exactly one shared site. Discard all parity demands and reserve
        # the nine-site charges only for planes outside the meeting pair.
        for j in range(3):
            if u < 2 - j or v < j or free + 1 < 0:
                continue
            bill = F(free + 1 + 3 * (v - j), 4) + F(35, 48) * (4 + j)
            require(bill > 4, ("one shared site", u, v, j, bill))
    require(equality == [(4, 0, 4)], equality)
    require(2 * 3 > 4 - 1, "three outside lines use six distinct neighbors")
    print(
        "Shared triple forces",
        forced,
        "costly lines. Only equality before pair counting:",
        equality,
    )


def main():
    argparse.ArgumentParser(description=__doc__, allow_abbrev=False).parse_args()
    line_checks()
    local_table()
    site_prices()
    incidence()
    print("Verified the deficit-four checks. Cap 1371.")


if __name__ == "__main__":
    main()
