#!/usr/bin/env python3
"""Exact local data and integer check for plane deficits of four and five units."""

import argparse
from fractions import Fraction as F
from itertools import combinations_with_replacement, product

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


def local_table(limit):
    require(limit in (4, 5), "supported deficits")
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
        if budget - upper(a, e) > limit:
            continue
        if a <= 1:
            shapes = [(0, (), budget, set())]
        else:
            shapes = near_shapes(a, w, e, budget, limit=limit)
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
            if limit == 5 and key in {(11, 16), (13, 26)}:
                require(
                    w == x and min(degrees) >= 3, ("promoted coverage", key, degrees)
                )
                require(
                    all(7 <= sum(q) - 3 <= 15 for q in opts),
                    ("promoted line", key, opts),
                )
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
            **(
                {
                    (6, 1): F(9, 2),
                    (7, 4): F(99, 20),
                    (10, 12): F(115, 24),
                    (12, 20): F(5),
                }
                if limit == 5
                else {}
            ),
        },
        bounds,
    )
    print("Profiles:", profiles, "long pencil minimum:", longest)
    print(
        "Exceptional plane lower bounds:",
        [(x, a, str(b)) for (x, a), b in sorted(bounds.items())],
    )
    print("Positive exceptional counts:", sorted(counts))
    return bounds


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


def five_units(bounds):
    # The 11- and 13-site profiles retain their whole plane surplus.
    for c in range(7, 16):
        require(price(c) >= F(3 + c, 4) + F(1, 24), ("large without shares", c))
    other = [(x, a, v) for (x, a), v in bounds.items() if x not in (11, 13)]
    for x, a, cost in other:
        require(4 * cost > x and cost >= F(43, 20), ("other plane", x, a, cost))
        if x % 2:
            require(8 * cost > 12 + x, ("odd exceptional", x, a, cost))
    # Minimum nonshared count on each side of a common triple.
    high = [
        q
        for q in product(range(2, 7), repeat=3)
        if min(q) >= 3 or sorted(q) == [2, 3, 3]
    ]
    forced = min(
        sum((a - 1) * (b >= 3) for a, b in zip(s, t))
        for s, t in product(high, repeat=2)
    )
    require(forced == 3, ("forced per side", forced))
    line = F(35, 48)
    require(6 * line + F(3, 4) > 5 and 7 * line > 5, "six costly lines")
    require(6 * line + F(43, 20) - F(2, 4) > 5, "shared triple with exception")
    require(4 * line + 2 * (F(43, 20) - F(2, 4)) > 5, "two exceptions at a star")
    require(5 * line + F(43, 20) > 5, "promoted participant")
    require(7 * line + F(43, 20) - 1 > 5, "two meeting sites")
    require(6 * line + F(43, 20) - F(3, 4) > 5, "three participants with exception")
    # Preserve the actual exceptional profiles in this enumeration,
    # including their individual sizes and parities.
    possible = []
    stars = []
    for count in range(3):
        for extra in combinations_with_replacement(other, count):
            xs = sum(x for x, _, _ in extra)
            charge = sum(b for _, _, b in extra)
            odd = sum(x % 2 for x, _, _ in extra)
            for u, v, y, w in product(range(5), range(4), range(3), range(3)):
                if count + y + w > 2:
                    continue
                covered = 7 * u + 9 * v + 11 * y + 13 * w
                demands = 3 * u + 6 * v + 7 * y
                base = charge + F(3, 4) * v + F(43, 20) * y + F(9, 4) * w
                for t in range(min(demands, odd * (u + v + y)) + 1):
                    for j in (0, 2, 3):
                        for nine in range(j + 1):
                            union = covered + 7 * j + 2 * nine - max(0, j - 1)
                            if union > 32:
                                continue
                            outside = max(0, 32 - union - xs + 2 * t)
                            bill = (
                                base
                                + F(outside + demands - t, 4)
                                + (2 * j + nine) * line
                                - F(count * j, 4)
                            )
                            if j:
                                stars.append(bill)
                            if bill <= 5:
                                require(
                                    not extra and j == 0,
                                    ("unexpected profile", extra, j, bill),
                                )
                                possible.append((u, v, y, w, outside, bill))
    require(min(stars) == F(17, 3), "minimum one-site overlap")
    require(
        sorted(possible)
        == [
            (2, 0, 0, 1, 5, 5),
            (3, 0, 0, 0, 11, 5),
            (3, 1, 0, 0, 2, 5),
            (4, 0, 0, 0, 4, 4),
        ],
        possible,
    )
    require(max(5, 2) < 1 + 2 * 3 and (2 * 11) % 4 != 0, "outside equality cases")
    print("Minimum overlap bill:", min(stars), "Disjoint profiles:", sorted(possible))


def four_outside():
    # Four sites with total remaining budget two. Mark every incidence
    # inside a seven-plane on any triple not contained in a large plane.
    for d in range(16):
        h = C / d + F(d - 1, 2) - F(7, 3) if d else None
        cost = d * h if d else C
        if d in (2, 3, 4):
            require(
                cost >= F(1, 4) + F(1, 3) * (d == 2) + F(2, 3) * (d == 4),
                ("outside", d),
            )
        else:
            require(cost + F(3, 4) > 2, ("excluded outside degree", d))
        if d >= 4:
            require(h >= F(11, 48), ("high flag", d))
    require(price(1) - F(1, 2) == F(1, 4), "two-triple join surplus")
    for j in (1, 2, 3):
        require(j - j * (j - 1) // 2 <= 3 - j, ("pair packing", j))
    checks = 0
    for a, c in product(range(5), repeat=2):
        if a + c > 4:
            continue
        incidences = 12 - a + c
        # After paying at least one for the outside sites, at most one
        # remains for flags at 1/12 each. This includes all-inside triples.
        for flags in range(incidences - 6, 13):
            for low in range(flags + 1):
                high = flags - low
                # The smallest possible number of five-site joins
                # is enough since the excess increases in that number.
                joins = max(0, (4 * low - 3 * high + 1) // 2)
                bill = (
                    F(1)
                    + F(a, 3)
                    + F(2 * c, 3)
                    + F(low, 12)
                    + F(11 * high, 48)
                    + F(joins, 4)
                )
                require(bill > 2, ("four outside", a, c, low, high, joins, bill))
                checks += 1
    print("Four outside sites:", checks, "flag allocations excluded")


def main():
    parser = argparse.ArgumentParser(description=__doc__, allow_abbrev=False)
    parser.add_argument("--deficit", type=int, choices=(4, 5), default=4)
    limit = parser.parse_args().deficit
    line_checks()
    bounds = local_table(limit)
    site_prices()
    incidence()
    if limit == 5:
        five_units(bounds)
        four_outside()
    print("Verified deficit", limit, "plane cap", 1375 - limit)


if __name__ == "__main__":
    main()
