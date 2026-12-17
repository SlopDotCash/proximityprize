#!/usr/bin/env python3
"""Exact accounting for overlapping large planes at deficit six."""

from fractions import Fraction as F
from itertools import combinations_with_replacement, product
from math import comb

from probe_affine_line_pencils import C, price, require
from probe_plane_external_components import (
    EXTRA,
    direction_graph,
    exceptional_prices,
    isolated_profiles,
    outside_degrees,
    profiles,
)

LINE = F(35, 48)
HIGH = F(3, 80)
RICH = F(1, 3)
LIMIT = 6


def local():
    for c in range(6, 16):
        require(price(c) >= F(3 + c, 4) + F(1, 24) + RICH, ("rich plane", c))
    for d in range(1, 16):
        excess = C / d + F(d - 1, 4) - F(29, 16)
        require(excess >= (HIGH if d >= 5 else 0), ("degree excess", d))
    require(2 * price(5) + C * (F(2, 4) + F(1, 5)) - 7 == F(7, 120), "shared line")
    require(
        price(5) + 2 * (price(1) + F(1, 4)) + C * (F(1, 4) + F(2, 3)) - 7 == F(15, 16),
        "two five-site joins",
    )
    # If both of those joins occur and the selected triple has another
    # active plane we can instead use its extra 3/4 base payment.
    require(LINE + F(3, 4) > F(15, 16), "four active planes")
    require(min(EXTRA.values()) >= F(43, 20), "exceptional minimum")


def shared():
    # Forced nonshared triples on a shared line. An entry 3 allows all
    # higher degrees as well. The two seven-site patterns can be permuted.
    kinds = [(2, 3, 3), (3, 2, 3), (3, 3, 2), (3, 3, 3)]
    bills = {}
    for s, t in product(kinds, repeat=2):
        a = sum((u - 1) * (v >= 3) for u, v in zip(s, t))
        b = sum((v - 1) * (u >= 3) for u, v in zip(s, t))
        high = sum((u + v - 2) * (u == v == 3) for u, v in zip(s, t))
        require(a >= 3 and b >= 3, ("incident", s, t))
        require((a + b) * LINE + F(43, 20) - F(2, 4) > LIMIT, "shared plus exception")
        if min(s) == 3 or min(t) == 3:
            rich = a * (min(s) == 3) + b * (min(t) == 3)
            require((a + b) * LINE + rich * RICH > LIMIT, ("rich sharing", s, t))
            continue
        bill = (a + b) * LINE + high * HIGH
        if s == t:
            require(bill > LIMIT, "matching low sites")
            continue
        bill += F(7, 120)
        require(bill + 2 * LINE > LIMIT, "no two further costly lines")
        require(bill + 2 * F(3, 4) > LIMIT, "at most one isolated plane")
        require(bill + F(32 - 11 - 13, 4) > LIMIT, "remaining coverage")
        bills[s, t] = bill
    require(len(bills) == 6 and min(bills.values()) == F(55, 12), "different low sites")
    print("Shared line: minimum charge", min(bills.values()))


def several_sites():
    for i in (2, 3):
        lines = 4 * i - comb(i, 2)
        require(lines * LINE + F(43, 20) - F(2 * i, 4) > LIMIT, ("exception", i))
    require((4 * 3 - 3) * LINE > LIMIT, "three meetings")
    require((6 + 4 - 1) * LINE > LIMIT, "three participants and a second meeting")
    require(7 * LINE + 3 * RICH > LIMIT, "a larger participant")
    # With at most three participants, the two meetings save at least
    # two sites from the sum of their sizes. Four participants give
    # disjoint sets of selected lines because no triple is shared.
    for p in (2, 3, 4):
        for u, v, y, w in product(range(5), range(4), range(3), range(3)):
            occupied = 7 * p - 2 + 7 * u + 9 * v + 11 * y + 13 * w
            if occupied > 32:
                continue
            cost = (
                LINE * (7 + (p == 4))
                + F(32 - occupied + 3 * u + 9 * v + 7 * y, 4)
                + F(43 * y, 20)
                + F(9 * w, 4)
            )
            require(cost > LIMIT, ("two sites", p, u, v, y, w, cost))
    print("Two or more overlap sites excluded")


def one_site():
    require(10 * LINE > LIMIT, "five participants")
    require(5 * LINE + 3 * RICH + F(43, 20) > LIMIT, "eleven or thirteen participates")
    require(
        10 * LINE + F(43, 20) - F(5, 4) > LIMIT,
        "one exception with five participants",
    )
    found = set()
    checks = 0
    for m in range(3):
        for extra in combinations_with_replacement(EXTRA, m):
            x = sum(k[0] for k in extra)
            odd = sum(k[0] % 2 for k in extra)
            cost = sum(EXTRA[k] for k in extra)
            for u, v, y, w in product(range(5), range(4), range(3), range(3)):
                if m + y + w > 2:
                    continue
                cover = 7 * u + 9 * v + 11 * y + 13 * w
                demands = 3 * u + 6 * v + 7 * y
                for j in (2, 3, 4):
                    for k in range(j + 1):
                        used = cover + 6 * j + 1 + 2 * k
                        if used > 32:
                            continue
                        for t in range(min(demands, odd * (u + v + y)) + 1):
                            outside = max(0, 32 + 2 * t - used - x)
                            total = (
                                cost
                                + F(3 * v, 4)
                                + F(43 * y, 20)
                                + F(9 * w, 4)
                                + F(outside + demands - t - m * j, 4)
                                + (2 * j + k) * LINE
                                + 3 * k * RICH
                            )
                            checks += 1
                            if total <= LIMIT:
                                found.add((u, v, y, w, extra, j, k, t, outside, total))
    require(
        found == {(2, 0, 0, 0, (), 2, 0, 0, 5, F(17, 3))}, ("one-site survivors", found)
    )
    slack = LIMIT - F(17, 3)
    require(LINE > slack, "third line through the meeting point")
    require(4 * F(11, 48) > slack, "Pasch through the meeting point")
    require(4 * (F(15, 16) - LINE) > slack, "only five-site joins")
    print("One meeting:", checks, "profiles, minimum", F(17, 3), "final slack excluded")


def main():
    profiles()
    local()
    shared()
    several_sites()
    one_site()
    direction_graph()
    outside_degrees()
    isolated_profiles(exceptional_prices())
    print("Deficit six excluded. Plane cap 1369.")


if __name__ == "__main__":
    main()
