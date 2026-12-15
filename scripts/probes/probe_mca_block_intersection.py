#!/usr/bin/env python3
"""Verify the half-rate comparisons and label counts in mca-block-intersection.md."""

import argparse
from fractions import Fraction as F
from math import ceil

import probe_mca_residual_quotient as rq

S = F(70177, 100000)
J = 200
SMALL = 1_500_000
BIG = 31_000_000
N = 2**30


def rectangle(q, h):
    """Sum the rectangular arrays of new dimensions over all T layers."""
    assert 0 < h < q < 2 * h
    a = 2 * h - q
    r = a // 2
    total = (a + 1) * r * (r + 1) // 2 - r * (r + 1) * (2 * r + 1) // 3
    assert total == sum(
        max(0, q - 2 * d - 1) * (h + d + 1 - q) for d in range(q - h, q)
    )
    return total


def radial():
    r, h, t, B = 1000, 1015, 11, BIG
    assert 2 * (r * S - F(7, 2)) > h + 6
    assert max(2 * (r * S + 3 * t), r + 7 * t + h) < B - J
    gain = {}
    for m in range(2, 7):
        q = r + t * m
        assert q - h > m and B > 2 * h + J
        i = rectangle(q - m - 1, h - 1)
        a = rectangle(q, h)
        gain[m + 1] = (B + 1 - h - J) * i - (B + 1 - h) * a
        assert gain[m + 1] > 0
        print("radial", m, i, a, gain[m + 1])
    W = r * S + F(5 * t, 2)
    for j in (0, J):
        costs = {}
        for e in range(2):
            for o in range(2 * e, 8):
                q = r + t * (o - e)
                costs[o, e] = (
                    rq.rank(q, h, B) - rq.rank(q - o, h - 1, B - j) - e * gain.get(o, 0)
                )
        base = costs[4, 1]
        slope = F(costs[5, 1] - base, 8)
        assert all(
            c <= base + slope * (o * o - e * (o + 1) - 11)
            for (o, e), c in costs.items()
        )
        K = rq.count(W, h, B) - rq.count(W - 3, h - 1, B - j)
        L = rq.count(r * S - F(7, 2), h - 1, B - j)
        margin = (
            rq.source(W, h, B)
            - rq.source(W - 3, h - 1, B - j)
            - base
            - 4 * slope
            - 18 * h * t * (6 * t + 2)
        )
        control = margin - F(gain[4] + gain[5], 2)
        print(
            "six",
            j,
            margin,
            slope - t * K,
            L + t * K - 11 * slope,
            "without extra blocks",
            control,
        )
        assert margin > 0 > control and slope > t * K > 0 and L + t * K > 11 * slope
    return gain


def quartic():
    rq.discriminant()
    center = ((3, 3, 3, 3), (4, 2, 3, 3), (4, 4, 1, 3), (4, 4, 4, 0))
    for o, d in enumerate(rq.DISC):
        orders = [sum(rq.phi(o, i) for i in term) for term in center]
        rho = min(orders)
        assert rho == (0, 0, 0, 0, 3, 4, 8)[o]
        assert 11 * (o - 4) <= 2 * (d - 7) + rho - 3 and 5 * (o - 4) <= d - 7
        if o >= 3:
            assert min(orders[1:]) >= (5 if o >= 5 else 1)
        # Repeated quartics, as in the residual quotient test.
        for c in range(rq.phi(o, 4), max(o, 1) + 1):
            flag = int((not c and o >= 3) or o >= c + 4)
            for e in range(1 + int(o >= 2)):
                if c == 0 and e and o != 3:
                    continue
                assert 11 * o <= 28 + 9 * c + o * o - e * (o + 1)
            assert o <= F(8, 3) + F(c, 2) + (F(5, 2) * c + o * flag) / 3
    print(
        "squarefree",
        rq.uniform(550, F(5, 2), 3, lambda w: (1 + 16 * w) / 11),
        rq.uniform(650, F(5, 2), F(14, 5), lambda w: F(13, 4) + 3 * (w - F(5, 2))),
        rq.uniform(650, F(14, 5), 3, lambda w: 4 + (6 * w - 16) / 5),
    )
    print(
        "repeated",
        rq.uniform(
            1000, F(5, 2), 3, lambda w: (28 + 9 * (w - F(5, 2)) + 9 * w - F(25, 2)) / 11
        ),
        rq.uniform(
            1000,
            F(5, 2),
            3,
            lambda w: (
                F(8, 3) + F(1, 2) * (w - F(5, 2)) + (w + F(5, 2) * (w - F(5, 2))) / 3
            ),
        ),
    )


def large_linear():
    r, h, B = 400, 200, SMALL
    margins = []
    for a in range(7, 27):
        m = (68 * a + 50) // 100
        assert all(
            2 * m * o <= max(0, o * o - o - 1) + 1 + m * (m + 1) for o in range(a + 2)
        )
        for j in (0, J):
            costs = [
                rq.rank(r, h, B) - rq.rank(r - o, h - 1, B - j) for o in range(a + 2)
            ]
            slope = costs[1] - costs[0]
            assert slope > 0 and all(
                c <= costs[0] + o * slope for o, c in enumerate(costs)
            )
            for w in (F(a, 2), F(a + 1, 2)):
                mean = ((2 * a - 1) * w - F(a * a, 2) + 1 + m * (m + 1)) / (2 * m)
                margins.append(
                    rq.source(r * S, h, B)
                    - rq.source(r * S - w, h - 1, B - j)
                    - costs[0]
                    - mean * slope
                )
    print("large linear", len(margins), min(margins))
    assert min(margins) > 0


# (first b, r, h, successive t values)
PROFILES = {
    2: [
        (2, 300, 40, [18, 17, 16, 15]),
        (6, 400, 60, [21, 20, 18]),
        (9, 400, 80, [20]),
        (10, 200, 40, [9]),
        (11, 300, 100, [14, 13, 12, 11]),
        (15, 200, 60, [7, 6]),
        (17, 200, 80, [6, 6, 5, 5]),
        (21, 200, 60, [5, 5, 4, 4, 4, 4]),
    ],
    3: [
        (3, 400, 60, [18, 17]),
        (5, 300, 40, [11]),
        (6, 400, 60, [16, 15, 14, 14]),
        (10, 300, 40, [9]),
        (11, 300, 60, [11, 10, 10]),
        (14, 200, 40, [6]),
        (15, 300, 60, [9]),
        (16, 200, 60, [6, 6, 5, 5, 5, 5, 4, 4]),
        (24, 200, 40, [4, 4, 4]),
    ],
}


def higher():
    for v, rows in PROFILES.items():
        covered = []
        margins = []
        for lo, r, h, steps in rows:
            for a, t in enumerate(steps, lo):
                covered.append(a)
                W0 = r * S - F(t * (a - 1), 2)
                assert (
                    v * int(2 * W0) + (a - v) * h <= 2050
                    and v * SMALL + (J - v) * h <= v * SMALL + 100_000
                )
                # Split wherever a layer starts or stops contributing to either source.
                L, U = F(a, 2), F(a + 1, 2)
                knots = {L, U}
                base = r * S + F(t, 2)
                for m in (t, t + 1):
                    for i in range(
                        ceil(2 * (base - m * U)), int(2 * (base - m * L)) + 1
                    ):
                        knots.add((base - F(i, 2)) / m)
                assert min(knots) == L and max(knots) == U
                for j in (0, J):
                    top = max(
                        rq.rank(q, h, SMALL) - rq.rank(q - o, h - v, SMALL - j)
                        for o in range(a + v + 1)
                        for q in [max(0, r - t * max(o - 1, 0))]
                    )
                    for w in knots:
                        W = base - t * w
                        margin = (
                            rq.source(W, h, SMALL)
                            - rq.source(W - w, h - v, SMALL - j)
                            - top
                        )
                        assert margin > 0, (v, a, r, h, t, j, w, margin)
                        margins.append(margin)
        assert covered == list(range(v, 27))
        print("higher", v, len(margins), min(margins))


def prices():
    assert 9 * 26 + 3 * 40 <= 360 and 9 * 60000 + 3 * J <= 541000
    assert 5 * 26 <= 130 and 5 * J <= 1000 and 3 * 5 <= 15 and 3 * J <= 600
    assert S - F(1, 2) > F(1, 5) and 2 * 6900 * 6899 < 2**28
    assert (
        3 * J * 4 * (52 - 4) * 100 < 236000 * 49
        and 3 * J * 2 * (12 - 2) * 100 < 24500 * 49
    )
    for a, h, W, B in [
        (5, 1000, 2000 * S, SMALL),
        (6, 1015, 1000 * S + 33, BIG),
        (26, 200, 400 * S, SMALL),
    ]:
        assert int(2 * W) + (a - 1) * h <= 6900 and B + (J - 1) * h <= 31_300_000
        if a > 6:
            assert B + (J - 1) * h <= 1_600_000
    early = [(360, 541000), (130, 1000), (15, 600)]
    prior = early + [(2050, 4_600_000), (2050, 3_100_000)]
    large = prior + [(6900, 31_300_000)]

    def price(groups, n):
        return sum(d * n + 10 * d * j + 5 * j for d, j in groups) + 202 * n + 10600

    def short(n):
        return price(early, n) + 236000 * n * n

    def middle(n):
        return price(prior, n) + max(24500 * n * n, price([(6900, 1_600_000)], n))

    def long(n):
        return price(large, n)

    for f, lo, hi in [(short, 10, 1100), (middle, 1100, 9500), (long, 9500, 9501)]:
        for n in (lo, hi):
            margin = 2**28 * n - f(n)
            print(f.__name__, n, f(n), margin)
            assert margin > 0
    assert long(1) - long(0) < 2**28
    A = ceil(S * N)
    L = N - A + 1
    assert 10 * max(j for d, j in large) <= L
    cost = sum(d * L + 5 * j for d, j in large) + 202 * N + 10600
    print("production", A, L, cost, 2**42 - cost)
    print(
        "price coefficients",
        [(price(g, 0), price(g, 1) - price(g, 0)) for g in [early, prior, large]],
    )
    assert cost < 2**42


def main():
    if not __debug__:
        raise RuntimeError("This verifier requires Python assertions")
    for r, h, B, d in [(19, 3, 60000, 26), (29, 9, J, 40)]:
        margin = rq.source(r * S, h, B) - rq.rank(r, h, B)
        print("primary", r, h, B, d, margin)
        assert margin > 0 and int(2 * r * S) == d
    # Reuse the small-linear test under the new agreement and degree budgets.
    old = rq.s, rq.H, rq.J
    try:
        rq.s, rq.H, rq.J = S, SMALL, J
        rq.small_value_degree()
        quartic()
    finally:
        rq.s, rq.H, rq.J = old
    radial()
    large_linear()
    higher()
    prices()


if __name__ == "__main__":
    argparse.ArgumentParser(description=__doc__, allow_abbrev=False).parse_args()
    main()
