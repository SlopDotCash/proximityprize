#!/usr/bin/env python3
"""Exact finite checks for the 32-site line-pencil argument in affine-line-pencils.md."""

import argparse
from fractions import Fraction as F
from functools import cache
from itertools import combinations, combinations_with_replacement, permutations, product
from math import comb

from probe_four_hit_hesse_exclusion import HESSE, balanced, require, sts9


def hesse_deletion():
    """Any requested point can play the missing point 5 in the normalized STS."""
    sts9()
    coords = [(0, 0), (1, 0), (2, 0), (0, 1), (2, 1), (1, 1), (0, 2), (1, 2), (2, 2)]
    orbit = set()
    for a, b in coords:
        p = [coords.index(((x + a) % 3, (y + b) % 3)) for x, y in coords]
        image = {tuple(sorted(p[i] for i in line)) for line in HESSE}
        require(image == set(HESSE), "bad translation")
        orbit.add(p[5])
    require(orbit == set(range(9)), "point 5 must reach every vertex")
    require(
        {"".join(map(str, line)) for line in HESSE if 5 not in line}
        == set("012 036 047 138 146 237 248 678".split()),
        "eight-point configuration",
    )


def matchings(vertices, used):
    if not vertices:
        yield ()
        return
    i = min(vertices)
    for j in sorted(vertices - {i}):
        if (i, j) not in used:
            for rest in matchings(vertices - {i, j}, used):
                yield ((i, j),) + rest


def groups(t):
    """The high point on AB is 0, the high point on CD is t."""
    high = [(0, 1, 2), (0, 3, 4), (t, 5, 6)]
    used = {pair for line in high for pair in combinations(line, 2)}
    vertices = set(range(7))
    for a in matchings(vertices - {0}, used):
        for b in matchings(vertices - {0}, used | set(a)):
            for c in matchings(vertices - {t}, used | set(a) | set(b)):
                for d in matchings(vertices - {t}, used | set(a) | set(b) | set(c)):
                    yield a, b, c, d


def eleven_point_packings():
    for t, count in enumerate((48, 8)):
        base = (
            ((1, 3), (2, 5), (4, 6)),
            ((1, 4), (2, 6), (3, 5)),
            ((1 - t, 5), (2, 4), (3, 6)),
            ((1 - t, 6), (2, 3), (4, 5)),
        )
        high = {(0, 1, 2), (0, 3, 4), (t, 5, 6)}
        orbit = set()
        for p in permutations(range(7)):
            if (
                p[0]
                or p[t] != t
                or {tuple(sorted(p[i] for i in line)) for line in high} != high
            ):
                continue
            image = [
                tuple(sorted(tuple(sorted((p[i], p[j]))) for i, j in matching))
                for matching in base
            ]
            for u, v in product(range(2), repeat=2):
                orbit.add((image[u], image[1 - u], image[2 + v], image[3 - v]))
        actual = list(groups(t))
        require(
            len(actual) == len(set(actual)) == count and orbit == set(actual),
            (t, len(orbit)),
        )
        print(f"Eleven sites, t={t}: {count} ordered packings in one orbit.")


C = F(17, 4)
SMALL = (F(0), F(3, 4), F(11, 10), F(29, 20), F(9, 5), F(49, 24))


@cache
def target(k):
    m, r = divmod(k, 3)
    return 7 - C * (F(3 - r, m + 1) + F(r, m + 2))


@cache
def price(c):
    return SMALL[c] if c <= 5 else target(c)


def line_checks():
    # Exhaust the actual three site degrees as well as all compositions of k.
    for degrees in combinations_with_replacement(range(1, 16), 3):
        k = sum(degrees) - 3
        require(target(k) >= 7 - C * sum(F(1, d) for d in degrees), degrees)
    dp = [F(0)]
    for k in range(43):
        if k:
            dp.append(min(price(j) + dp[k - j] for j in range(1, k + 1)))
            require(price(k - 1) <= price(k), ("monotonicity", k))
        require(dp[k] >= target(k), ("line", k))
    for z in range(6, 43):
        slope = target(z + 1) - target(z)
        require(slope >= 0, ("slope", z))
        for c in range(43):
            require(price(c) <= target(z) + (c - z) * slope, ("majorant", z, c))


def upper(a, e):
    """Upper bound on the sum of the a pencil prices inside one plane."""
    if a <= 1:
        return F(0)
    if a <= 6:
        return a * price(a - 1)
    z = max(6, 2 * e // a)
    require(z <= 42, ("mean", a, e))
    return a * target(z) + (2 * e - a * z) * (target(z + 1) - target(z))


def plane_budget(x, d, a):
    r = x - d
    if d <= 3:
        q = F(3 * a * (x - 3), 29) + F((comb(x, 2) - 3 * a) * (x - 2), 30)
    else:
        triples = max(
            comb(x - 1, 2), comb(x, 3) - comb(d, 3) - min(d, r + 1) * comb(r, 2) // 3
        )
        q = F(triples, 10) + F(a * (x - 3), 290) + F(comb(d, 3) * r, 10 * (32 - d))
    return F(5, 2) * q + F(7, 29) * a * (x - 3) - 1


def profile_rows():
    for x in range(4, 33):
        for d in range(2, x):
            r = x - d
            m = (x - 1) // 2
            alpha, beta = r // 2, min(m, r - 1)
            if d == 2:
                cap = 0
            elif d == 3:
                cap = x * m // 3
            else:
                cap = (
                    min(
                        d * alpha + r * beta,
                        comb(x, 2) - comb(d, 2),
                        2 * d * alpha + comb(r, 2),
                    )
                    // 3
                )
            for a in range(cap + 1):
                if d == 3 and (
                    not a
                    or (x, a) in {(5, 3), (7, 7), (8, 8), (9, 11), (9, 12), (11, 17)}
                ):
                    continue
                budget = plane_budget(x, d, a)
                if a < 2:
                    yield x, d, a, 3 * a, 0, budget
                    continue
                for w in range(5, min(x, 3 * a) + 1):
                    h = (w - 1) // 2
                    if 3 * a > w * h or balanced(w, 3 * a) > comb(a, 2):
                        continue
                    u, v = divmod(3 * a - w, h - 1)
                    e = min(comb(a, 2), u * comb(h, 2) + comb(v + 1, 2))
                    if w % 2:
                        defect = w * h - 3 * a
                        if defect in (1, 2):
                            continue
                        if 3 <= defect <= 7:
                            # Two cycles of lengths 3,4 may share two vertices.
                            e = min(
                                e,
                                w * comb(h, 2) - (h - 1) * defect + max(0, defect - 5),
                            )
                    if d > 3:
                        missing = d * alpha + r * beta - 3 * a
                        e = min(
                            e,
                            3 * a * (beta - 1) // 2,
                            d * comb(alpha, 2)
                            + r * comb(beta, 2)
                            - missing * (alpha - 1) // 2,
                        )
                        if (x, d, a) == (11, 4, 15):
                            e = min(e, 75)
                    yield x, d, a, w, e, budget


def near_shapes(a, w, e, budget, *, limit=1):
    for degrees in combinations_with_replacement(range(1, (w - 1) // 2 + 1), w):
        if sum(degrees) != 3 * a:
            continue
        actual = sum(comb(b, 2) for b in degrees)
        if actual > e:
            continue
        unused = [w - 1 - 2 * b for b in degrees]
        if max(unused) >= max(1, sum(z > 0 for z in unused)):
            continue
        options = set()
        for triple in combinations(degrees, 3):
            c = sum(triple) - 3
            if 0 <= a - 1 - c <= comb(w - 3, 2) // 3:
                options.add(triple)
        if not options:
            continue
        lo = min(map(sum, options)) - 3
        hi = max(map(sum, options)) - 3
        options = {
            q
            for q in options
            if (a - 1) * lo <= 2 * actual - (sum(q) - 3) <= (a - 1) * hi
        }
        gap = budget - upper(a, actual)
        if options and gap <= limit:
            yield actual, degrees, gap, options


def digits(values):
    return "".join(map(str, values))


def plane_checks():
    count = 0
    rows = set()
    minimum = {}
    grouped = {}
    for x, d, a, w, e, budget in profile_rows():
        count += 1
        slack = budget - upper(a, e)
        require(slack >= 0, ("plane", x, d, a, w, e, slack))
        if slack > 1 or a < 2:
            continue
        for actual, ds, gap, options in near_shapes(a, w, e, budget):
            shapes = " ".join(digits(q) for q in sorted(options))
            rows.add((x, d, a, w, actual, digits(ds), gap, shapes))
            for q in options:
                c = sum(q) - 3
                if c:
                    minimum[c] = min(minimum.get(c, gap), gap)
            total = budget - 7 * a + C * w
            require(total >= 0, ("component", x, d, a, w))
            if total <= 1:
                grouped[w] = min(grouped.get(w, total), total)
    print(f"Plane profiles checked: {count}")
    for row in sorted(rows):
        print(*row)
    require(
        rows
        == {
            (5, 3, 2, 5, 1, "11112", F(1, 2), "112"),
            (6, 3, 4, 6, 6, "222222", F(1, 5), "222"),
            (7, 3, 6, 7, 15, "2223333", 0, "233"),
            (8, 3, 7, 7, 21, "3333333", F(3, 4), "333"),
            (9, 3, 10, 9, 37, "233334444", F(1, 24), "233 234 244 333 334 344 444"),
            (9, 3, 10, 9, 36, "333333444", F(3, 4), "333 334 344 444"),
            (10, 3, 13, 10, 57, "3444444444", 0, "344 444"),
        },
        "near-equality table",
    )
    require(grouped == {7: 0, 9: F(3, 4), 10: 0}, grouped)
    return minimum, grouped


def stability_checks(minimum, grouped):
    # Charge a single K for all its active planes. The DP counts the number
    # of parts up to saturation at three, while keeping k exact.
    dp = {(0, 0): F(0)}
    for k in range(43):
        for n in range(4):
            if (k, n) not in dp:
                continue
            for c, b in minimum.items():
                if k + c <= 42:
                    key = (k + c, min(3, n + 1))
                    val = dp[k, n] + price(c) + b
                    dp[key] = min(dp.get(key, val), val)
    least = min(v - target(k) for (k, n), v in dp.items() if n == 3)
    require(least == F(263, 240) > 1, least)
    require(-target(0) > 1, "isolated line")
    for c in (5, 6, 7):
        require(2 * minimum[1] + price(1) + price(c) - target(c + 1) > 1, ("high", c))
    for cs in combinations_with_replacement((1, 3), 3):
        cost = sum(minimum[c] for c in cs)
        for i, j in combinations(cs, 2):
            cost += price(i) + price(j) - target(i + j)
        require(cost > 1, ("noncoplanar", cs))
    parts = [
        ws
        for n in range(1, 32 // min(grouped) + 1)
        for ws in combinations_with_replacement(sorted(grouped), n)
        if sum(ws) == 32
    ]
    require(parts == [(7, 7, 9, 9)] and sum(grouped[w] for w in parts[0]) > 1, parts)
    require(F(5, 2) * 496 + 32 * C == 1376, "global bound")
    print(f"Three or more active planes cost at least {least}.")
    print("Only covered-size partition:", parts[0], "with cost at least 3/2.")
    print("Integer cap under the eight-point exclusion: 1374.")


def main():
    argparse.ArgumentParser(description=__doc__).parse_args()
    hesse_deletion()
    eleven_point_packings()
    line_checks()
    stability_checks(*plane_checks())


if __name__ == "__main__":
    main()
