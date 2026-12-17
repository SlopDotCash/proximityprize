#!/usr/bin/env python3
"""Overlap alternatives for the 32-site plane count with seven units available."""

from fractions import Fraction as F
from itertools import combinations_with_replacement, product

from probe_affine_line_pencils import C, price, require
from probe_plane_exact_sites import inventory
from probe_plane_overlaps import HIGH, LINE, RICH, local

SEVEN = 7
NINE = F(11, 24)
EXCEPTION = F(11, 5)
LOW = F(1, 12)
FLAG = F(11, 48)


def incident_prices(lower):
    local()
    require(min(lower.values()) == EXCEPTION, "improved minimum exception cost")
    for c in range(6, 10):
        require(price(c) >= F(3 + c, 4) + F(1, 24) + NINE, ("nine", c))
    for d in range(5, 16):
        extra = C / d + F(d - 1, 4) - F(29, 16)
        require(extra >= HIGH and (d < 6 or extra >= F(7, 48)), ("central site", d))
    # A triple of a seven-plane met at a high site by one further
    # active plane through that site, with no other large incident plane.
    for v, c, s in [((4, 2, 3), 1, F(1, 4)), ((4, 3, 4), 3, F(1, 20))]:
        cost = price(5) + price(c) + s - 7 + sum(C / d for d in v)
        require(cost >= LOW, ("one join", v, cost))


def shared(lower):
    require(9 * LINE + 4 * RICH > SEVEN, "shared with a larger plane")
    # If the low sites coincide, eight lines already use all but 13/15.
    same = 8 * (LINE + HIGH)
    require(same + EXCEPTION - F(1, 2) > SEVEN, "coincident low sites and exception")
    common = 2 * price(5) + C * (F(1, 3) + F(2, 5)) - 7
    require(common == F(1, 5) and same + common + LINE > SEVEN, "no ninth line")
    # Different low sites. First account for exceptions.
    base = 6 * LINE + 4 * HIGH
    require(base + 2 * (EXCEPTION - F(1, 2)) > SEVEN, "two exceptions")
    require(
        base + EXCEPTION - F(1, 2) + 2 * LINE - F(1, 4) > SEVEN,
        "exception and extra overlap",
    )
    allowed = [x for (x, a), b in lower.items() if base + b - F(1, 2) <= SEVEN]
    require(max(allowed) == 7, "exceptional coverage")
    # Each isolated plane still needs at least 1/2, including a deduction
    # for its one possible exceptional partner.
    require(base + EXCEPTION - F(1, 2) + 1 > SEVEN, "two isolated planes")
    require(
        base + EXCEPTION - F(1, 2) + F(32 - 11 - 9 - 7, 4) > SEVEN,
        "exceptional coverage",
    )
    # No exception. Select each common line only once. Families of at
    # least two further lines in a universe of three meet in at most one.
    bill = base + F(7, 120)
    require(bill == F(55, 12) and bill + 4 * LINE > SEVEN, "at most three extra lines")
    require(bill + 3 * LINE + RICH > SEVEN, "three extra lines on seven-planes only")
    require(bill + 3 * LINE + F(3, 4) > SEVEN, "three extra lines preclude isolation")
    require(
        bill + 2 * LINE + F(3, 2) > SEVEN, "at most one isolated plane with two lines"
    )
    require(
        bill + 2 * LINE + F(3, 4) + F(32 - 11 - 9 - 9, 4) > SEVEN,
        "one nonisolated and one isolated",
    )
    require(bill + 3 * LINE + F(32 - 11 - 2 * 7, 4) > SEVEN, "two nonisolated")
    require(bill + 3 * LINE + F(32 - 11 - 3 * 4, 4) > SEVEN, "three nonisolated")
    # If there is no other overlap, four further lines pay at least 1/12.
    # Retain the actual plane payments and parity demands in this last step.
    minimum = None
    for u, v, y, w in product(range(4), range(3), range(2), range(2)):
        z = 32 - 11 - 7 * u - 9 * v - 11 * y - 13 * w
        if z < 0:
            continue
        rest = F(z + 3 * u + 9 * v + 7 * y + 9 * w, 4) + F(43 * y, 20)
        minimum = rest if minimum is None else min(rest, minimum)
    require(minimum == F(9, 4) and bill + 4 * LOW + minimum > SEVEN, "pure shared pair")
    require(same + minimum > SEVEN, "matching low sites")
    print("Shared triple: remaining isolated contribution at least", minimum)


def distinct_sites():
    # Three selected sites force at least nine lines. Equality would
    # require a shared line joining two low sites inside a seven-plane.
    require(10 * LINE > SEVEN and 9 * LINE + EXCEPTION - F(6, 4) > SEVEN, "three sites")
    require(8 * LINE + EXCEPTION - 1 > SEVEN, "two sites with an exception")
    require(8 * LINE + 3 * NINE > SEVEN, "a nine-site participant")
    require(8 * LINE + F(43, 20) > SEVEN, "a larger participant")
    require(8 * LINE + F(6, 4) > SEVEN, "four participants")
    require(8 * LINE + F(32 - 19 - 9, 4) + F(3, 4) > SEVEN, "three and one isolated")
    require(8 * LINE + 2 * F(3, 4) > SEVEN, "two isolated")
    print("Two or more meeting sites excluded")


def one_site(lower):
    require(10 * LINE > SEVEN and EXCEPTION > F(5, 4), "at most four participants")
    promoted = 5 * LINE + 3 * RICH + F(43, 20)
    require(
        promoted + min(F(3, 4), EXCEPTION - 1) > SEVEN,
        "large participant with another plane",
    )
    require(
        promoted + F(32 - 13 - 13, 4) > SEVEN
        and 6 * LINE + 6 * RICH + F(43, 20) > SEVEN,
        "large participant",
    )
    rows = []
    checks = 0
    for j in (2, 3, 4):
        for k in range(j + 1):
            for u, v, y, w in product(range(5), range(4), range(3), range(3)):
                cover = 7 * u + 9 * v + 11 * y + 13 * w + 6 * j + 1 + 2 * k
                if cover > 32:
                    continue
                need = 3 * u + 6 * v + 7 * y
                for m in range(4 - y - w):
                    for extras in combinations_with_replacement(lower, m):
                        x = sum(x for x, _ in extras)
                        p = sum(lower[z] for z in extras)
                        odd = sum(x % 2 for x, _ in extras)
                        for t in range(min(need, (u + v + y) * odd) + 1):
                            z = max(0, 32 + 2 * t - cover - x)
                            bill = (
                                (2 * j + k) * LINE
                                + 3 * NINE * k
                                + F(3 * v + 9 * w + need - t - m * j + z, 4)
                                + F(43 * y, 20)
                                + p
                            )
                            checks += 1
                            if bill <= SEVEN:
                                rows.append(
                                    (j, k, u, v, y, w, extras, t, z, bill, cover)
                                )
    require(len(rows) == 17, "star inventory")
    difficult = []
    for j, k, u, v, y, w, extras, t, z, bill, cover in rows:
        require(k == 0 and len(extras) <= 1, ("star", j, k, extras))
        slack = SEVEN - bill
        if j >= 3:
            require(2 * j * F(7, 48) > slack, "three participants")
            continue
        if extras:
            x, a = extras[0]
            require((x, a) in [(6, 3), (7, 5)], "star exceptions")
            require(LINE + 5 * HIGH > slack, "low sites")
            # If the exception contains two selected lines, they cover
            # five further owner sites, separate from the isolated demands.
            z2 = max(0, 32 + 2 * t + 5 - cover - x)
            require(F(z2 - z, 4) > slack, "two selected lines in the exception")
            require(F(3, 4) + F(1, 4) > slack, "exactly one selected line")
            require(
                slack - F(1, 2) < min(2 * FLAG, 4 * (F(15, 16) - LINE)),
                "no selected line",
            )
        elif slack <= F(1, 3):
            require(slack < min(LINE, 4 * FLAG, 4 * (F(15, 16) - LINE)), "small slack")
        else:
            difficult.append((u, v, y, w, t, z, slack))
    require(difficult == [(2, 0, 0, 0, 0, 5, F(4, 3))], difficult)
    print(
        "One meeting:",
        checks,
        "tuples and",
        len(rows),
        "survivors. Last case",
        difficult[0],
    )


def last_pair():
    slack = F(4, 3)
    require(2 * LINE > slack, "two high sites")
    require(LINE + 5 * HIGH + min(2 * FLAG + 2 * LOW, F(3, 4)) > slack, "one high site")
    ordinary = F(15, 16) - LINE
    require(8 * FLAG > slack, "two Pasches")
    require(4 * FLAG + 2 * ordinary == slack, "one Pasch forces equality")
    require(F(3, 4) > ordinary, "fourth active plane")
    left = slack - 4 * ordinary
    require(left == F(1, 2) and left + ordinary < F(3, 4), "no fourth active plane")
    require(left < F(3, 4) and left < 5 * F(1, 3), "no crossings or outside design")
    print("The two seven-planes with five outside sites are excluded")


def main():
    lower, _ = inventory()
    incident_prices(lower)
    shared(lower)
    distinct_sites()
    one_site(lower)
    last_pair()
    print(
        "Deficit seven overlap checks passed. Combine with the disjoint proof for cap 1368."
    )


if __name__ == "__main__":
    main()
