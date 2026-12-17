#!/usr/bin/env python3
"""Exact charges for meetings in the deficit-eight argument on 32 sites."""

from fractions import Fraction as F
from itertools import combinations_with_replacement, product
from math import comb

from probe_affine_line_pencils import C, price, require
from probe_plane_eight_disjoint import inventory, multiset_rows
from probe_plane_exact_sites import g
from probe_plane_external_components import rest
from probe_plane_overlaps import LINE, HIGH
from probe_plane_seven_overlaps import FLAG, LOW, NINE, incident_prices

EXTRA = F(3, 4)
PAIR = F(7, 120)
FREE = F(15, 16) - LINE


def surcharge(r):
    return C / r + F(r - 1, 4) - F(29, 16)


def tables():
    lower, records = inventory()
    incident_prices(lower)
    loss = {}
    for key, rows in records.items():
        active = {sum(s) - 3 for _, _, opts in rows for s in opts if sum(s) > 3}
        loss[key] = max([F(0)] + [F(3 + c, 4) - price(c) for c in active])
    require(max(loss.values()) <= F(1, 4), "maximum loss")
    for k in (2, 3, 4, 5, 6):
        require(
            min(lower[t] - k * loss[t] for t in lower) == F(11, 5) - k * F(3, 20),
            ("net", k),
        )
    for r in range(4, 16):
        require(all(surcharge(d) >= surcharge(r) for d in range(r, 16)), "monotonic")
    for key in [(6, 3), (7, 5), (8, 7), (9, 9)]:
        require(
            all(sum(s) > 3 for _, _, opts in records[key] for s in opts), "active lines"
        )
    return lower, records, loss


def remaining(lower, loss, sites, flags, base, exact=True):
    """If sites is an upper bound only, allow it to overfill the 32 sites."""
    for m in range(4):
        for X in combinations_with_replacement(sorted(lower), m):
            bill = base + sum(lower[e] - flags * loss[e] for e in X)
            if bill > 8:
                continue
            size = sum(x for x, _ in X)
            odd = sum(x % 2 for x, _ in X)
            for u, v in product(range(5), range(4)):
                covered = sites + 7 * u + 9 * v
                if exact and covered > 32:
                    continue
                for t in range(min(3 * u + 6 * v, (u + v) * odd) + 1):
                    need = 32 + 2 * t - covered - size
                    slack = 8 - bill - F(3 * u + 9 * v + max(0, need) - t, 4)
                    if slack >= 0:
                        yield u, v, X, t, need, slack


def one_join(r, q, t):
    """One seven-owner, q further active ordinary/Pasch planes, t of them Pasch."""
    ds = (r + q, 5 - r + t, 3 + t)
    return price(5) + q + F(t, 2) - 7 + C * sum(F(1, d) for d in ds)


def shared(lower, loss):
    require(9 * LINE + 4 * NINE > 8, "shared with nine")
    same = 8 * (LINE + HIGH)
    diff = 6 * LINE + 4 * HIGH
    require(diff == F(181, 40) and diff + PAIR == F(55, 12), "six mandatory lines")
    require(same + F(19, 10) > 8 and diff + 2 * F(19, 10) > 8, "exception counts")
    require(
        diff + 3 * LINE + F(11, 5) - 5 * F(3, 20) > 8, "three new lines and exception"
    )
    for k in (0, 1):
        rows = remaining(
            lower, loss, 11 + 9 * k, 2 + k, diff + 2 * k * LINE, exact=False
        )
        require(not any(X for _, _, X, *_ in rows), "shared pair and exception")
    for r in (2, 3):
        for s in product(range(3, 5), repeat=3):
            ds = tuple(a + b - 1 for a, b in zip((r, 5 - r, 3), s))
            require(
                price(5) + price(sum(s) - 3) - 7 + C * sum(F(1, d) for d in ds) >= PAIR,
                "nine partner",
            )
    for ds, cost in [((3, 5, 5), F(1, 5)), ((4, 4, 5), PAIR)]:
        require(2 * price(5) - 7 + C * sum(F(1, d) for d in ds) == cost, "shared line")
    require(
        one_join(3, 1, 0) == F(31, 48) and one_join(3, 1, 1) == LOW > PAIR,
        "secondary lines",
    )
    base = min(same + F(1, 5), diff + 5 * PAIR)
    require(base + 5 * LINE > 8, "at most four new lines")
    require(base + 4 * LINE + 2 * NINE > 8, "only sevens for four")
    # p=1, p>=2 with three new lines, p=2 and p>=3 with four new lines.
    for n, cap, extra in [
        (2, 17, 0),
        (2, 19, 2 * NINE),
        (3, 20, 0),
        (3, 23, 0),
        (4, 25, 0),
    ]:
        require(
            not any(remaining({}, {}, cap, 0, base + n * LINE + extra, False)),
            ("coverage", n, cap, extra),
        )
    require(11 + comb(3, 2) * (9 - 5) == 23, "three lines")
    require(11 + comb(4, 2) * (7 - 5) + 2 == 25, "four lines")
    require(not any(remaining({}, {}, 11, 0, same + F(1, 5))), "same low sites")
    for u, v, X, t, need, slack in remaining({}, {}, 11, 0, diff + PAIR):
        for pasch in range(5):
            extra = (4 - pasch) * one_join(3, 1, 0) + pasch * (
                LOW + (3 * FLAG + LOW) / 3
            )
            require(extra > slack, ("four secondary lines", u, v, pasch, extra, slack))
    print("Shared triples excluded, shared base with secondary lines", base)


def several(lower, loss):
    for h in range(7):
        require(12 + h - min(3, 2 * h) >= 11, "three meeting sites")
    require(11 * LINE > 8, "eleven lines")
    require(10 * LINE + 6 * surcharge(6) > 8, "triple meeting and second meeting")
    require(8 * LINE + 3 * NINE + 2 * EXTRA > 8, "nine at a meeting")
    base = 8 * LINE + 2 * EXTRA + 5 * HIGH
    require(
        base + LINE > 8 and base + F(8, 5) > 8, "high role with nine lines or exception"
    )
    require(
        not any(remaining({}, {}, 19, 0, base, False)), "high role and repeated owner"
    )
    for k in (2, 3, 4):
        for u, v, X, t, need, slack in remaining(lower, loss, 7 * k - 2, k, 8 * LINE):
            require(k == 4 and not (u or v or t), "distinct pairs")
            if X:
                require(
                    X == ((6, 3),) and min(4 * loss[X[0]], F(3, 4)) > slack,
                    "meeting exception",
                )
            else:
                require(min(4 * FREE, 4 * FLAG) > slack, "ordinary or Pasch")
    print("Two or more distinct meeting sites excluded")


def stars(lower, loss):
    for j in range(2, 6):
        for k in range(j + 1):
            for h in range(k, j + 1):
                r = 2 * j + h
                # k nine-owners, h high roles including those k.
                forced = 2 * (j - h) * (h > 0) + 3 * h * (h > 1)
                base = r * (LINE + surcharge(r)) + 3 * NINE * k + EXTRA * forced
                for row in remaining(lower, loss, 6 * j + 1 + 2 * k, j, base):
                    yield j, k, h, *row


def pure_star(u, v):
    total = u + 2
    require(7 * total - 1 + 9 * v <= 32 and total <= 4, "single low meeting")
    for t in range(5):
        # t Pasches force four high incidences each. At most two
        # ordinary three-planes can each save one demand payment.
        room = total + F(1, 2) - (4 - t)
        if t:
            require(F(5, 12) * 4 * t > room, ("central Pasches", t))
        elif room >= 0:
            require(total == 4 and not v and room == F(1, 2), "four sevens")
            require(
                min(F(5, 12) * 2, F(5, 6), F(2, 3)) > room, "any noncentral crossing"
            )
            require(5 * min(g(d) for d in range(3)) > room, "last five sites")


def exception_star(X, need, slack, lower, loss, records):
    if len(X) == 2:
        # No selected line shared, or at least three covered sites repeated.
        require(
            min(2 * sum(loss[e] for e in X), F(max(0, need + 3) - max(0, need), 4))
            > slack,
            "two exceptions",
        )
        return
    (key,) = X
    for j in range(3):
        old = max(0, need)
        paid = F(max(0, need + (1 + 2 * j if j else 0)) - old, 4) + (2 - j) * loss[key]
        if j == 1:
            # If the extra plane is inactive there is no loss at all.
            paid += min(EXTRA, loss[key]) if key == (6, 2) else EXTRA
        if paid > slack:
            continue
        if j == 0:
            # At most one of a Pasch's extra lines can lie in the exception.
            paid += min(4 * FREE, 2 * FREE + 2 * FLAG, 4 * FLAG)
        if j == 2:
            # The exception is one of the four joins and contains the center.
            paid += min(2 * FREE, 4 * FLAG)
        if paid > slack:
            continue
        require(key in {(6, 3), (7, 5)}, ("remaining type", key, j, slack, paid))
        for ds, shapes, bill in multiset_rows(key, records):
            extra = bill - lower[key]
            if extra + paid > slack:
                continue
            # Every pair of lines meets. With two shared lines they
            # must both contain the center of the two participants.
            require(
                all(sum(s) - 3 == key[1] - 1 for s in shapes), "complete intersection"
            )
            line_costs = sorted(price(sum(s) - 3) + rest(s, False) for s in shapes)
            require(min(line_costs) > 0, "unshared line costs")
            extra += sum(line_costs[: len(shapes) - max(1, j)])
            require(
                paid + extra > slack,
                ("exceptional lines", key, j, need, slack, extra, paid),
            )


def single(lower, records, loss):
    require(
        [one_join(2, 2, t) for t in range(3)] == [F(15, 16), LINE, F(193, 240)],
        "ordinary center",
    )
    count = 0
    for j, k, h, u, v, X, t, need, slack in stars(lower, loss):
        count += 1
        require(k == h == 0 and j <= 3, ("meeting sites", j, k, h))
        if j == 3:
            if X:
                require(
                    X == ((6, 3),) and F(max(0, need + 3) - max(0, need), 4) > slack,
                    "three participants",
                )
            require(2 * EXTRA > slack, "four distinct joins")
        elif X:
            exception_star(X, need, slack, lower, loss, records)
        else:
            pure_star(u, v)
    require(count == 27, "single-site census")
    print("Single-site profiles before the last charges", count)


if __name__ == "__main__":
    lower, records, loss = tables()
    shared(lower, loss)
    several(lower, loss)
    single(lower, records, loss)
