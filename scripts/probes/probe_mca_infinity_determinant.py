#!/usr/bin/env python3
"""Replay the reciprocal-jet and mixed Hilbert comparisons at BLS half rate."""

import argparse
from fractions import Fraction as Q
from math import ceil, comb
from unittest.mock import patch

import probe_mca_pooled_degrees as base
from probe_mca_pooled_degrees import B, D, dot, k, n

A = 731465953
SECOND = (1200000, 548603, 259163, 137983000000)
V = 1634953
UNITS = 10**30
AXES = ((1, 0, 0), (0, 1, 0), (0, 0, 1))


def second_order():
    m, W, L, H = SECOND
    assert (m * A - 1) // D == (m * (A - 1) - 1) // D == V
    x, j, t, c, r = base.i, base.j, base.ell, base.s, base.c
    halfspaces = [
        c + t - H,
        j - x,
        x - t,
        t + 2 * x - 3 * V + 2 * m,
        x + j - W,
        x + 2 * j - 3 * L,
        r - x - j,
    ]
    bill = base.count(
        [(0, W), (0, L), (0, V), (0, H), (1, W), (0, 0)], [f.b() for f in halfspaces]
    )
    # Independently sum the index over x, using consecutive intervals in j,t.
    direct = 0
    for a in range(W + 1):
        top = min(a, L, W - a, (3 * L - a) // 2)
        end = min(V, 3 * V - 2 * m - 2 * a)
        assert top >= 0 and end >= a
        direct += ((top + 1) * a + top * (top + 1) // 2) * (
            (end - a + 1) * (2 * H + 2 - a - end) // 2
        )
    assert bill == direct == 4932188433192433263435231934574976
    dims, raw = base.profile(A, SECOND)
    assert dims == (H, V, W, L)
    assert base.second(A, *SECOND, correction=2 * bill) == raw
    assert raw + bill < 0 < raw + 2 * bill == 32686510112718775502023549321780
    control = base.profile(A - 1, SECOND)[1] + 2 * bill
    assert control == -16684138330326363920982814402678220
    print(
        "index sum",
        bill,
        "corrected surplus",
        raw + 2 * bill,
        "one less agreement",
        control,
    )


def add(u, v, scale=1):
    return tuple(a + scale * b for a, b in zip(u, v, strict=True))


def j5(point, g, u):
    """D_g D_u P_5 / 20 at the unshifted point, by polarization."""

    def volume(h, d, w):
        return Q(360 * (2 * h * d - d * d) * w**3 - 330 * h * w**4 + 85 * w**5, 216)

    def derivative(f):
        return (8 * (f(1) - f(-1)) - f(2) + f(-2)) / 12

    # A fifth-degree error in one variable is constant in the other.
    return (
        derivative(lambda a: derivative(lambda b: volume(*add(add(point, g, a), u, b))))
        / 20
    )


def graph(T, E, g, u):
    # Endpoint term and the exact integral of the interior quadratic in y.
    def at(y):
        point = add(T, (1, 1, 4), -y)

        def value(t):
            return j5(add(point, E, t), g, u)

        return (8 * (value(1) - value(-1)) - value(2) + value(-2)) / 12

    return j5(add(T, (1, 1, 4), -1), g, u) + (at(0) + 4 * at(Q(1, 2)) + at(1)) / 6


def lattice_counts(limit):
    # Prefix counts and first two moments of i+j+l with i+2j+3l at most w.
    total = [1] * (limit + 1)
    first = [0] * (limit + 1)
    square = [0] * (limit + 1)
    for step in (1, 2, 3):
        for w in range(step, limit + 1):
            t = w - step
            total[w] += total[t]
            square[w] += square[t] + 2 * first[t] + total[t]
            first[w] += first[t] + total[t]

    def size(caps, r):
        h, d, w = caps
        assert h >= d >= w >= 4 * r and w <= limit
        value = 0
        for a in range(r + 1):
            x, y, q = h - a, d - a, w - 4 * a
            value += (
                (y + 1) * (2 * x + 2 - y) * total[q]
                - (2 * x + 3) * first[q]
                + square[q]
            )
        assert value % 2 == 0
        return value // 2

    return size


def mixed_check(T, E, g, u, offset):
    size = lattice_counts(6 * ((offset + 3) * T[2] + (offset + 1) * E[2]))

    def value(m, n):
        caps = tuple(6 * (m * t + n * e) for t, e in zip(T, E, strict=True))
        r = 6 * (m + n)
        return (
            size(caps, r)
            - size(add(caps, g, -1), r)
            - size(add(caps, u, -1), r)
            + size(add(caps, add(g, u), -1), r)
        )

    return Q(
        sum(
            (-1) ** (3 - i)
            * comb(3, i)
            * (value(offset + i, offset + 1) - value(offset + i, offset))
            for i in range(4)
        ),
        6**4,
    )


def graph_vector(body, u):
    x, d, w = body
    T = (x - 1, d - 1, w - 2)
    E = (x, d, w + 1)
    assert x > d > w + 2 and w >= 7 and 7 * x < k and (x - 1) * (k + 4) >= n - A + 1
    assert (k + 4) % 6 == 0

    def entry(g):
        mixed = graph(T, E, g, u)
        assert mixed == mixed_check(T, E, g, u, 2) == mixed_check(T, E, g, u, 5)
        return (k + 4) ** 3 * mixed + 2 * base.b2 * j5((x, d, w + 2), g, u)

    vector = tuple(entry(g) for g in AXES)
    assert dot(body, vector) == entry(body)
    return vector


def prices():
    original = (1826, 92, 38)
    exit_body = (1154, 51, 15)
    early = (5000, 231, 94)
    middle = (154000, 1907, 784)
    bridge = (2250, 114, 46)
    a, b, c = (1826, 92, 40)
    area = b * (2 * a - b)
    reserve = 24 * a + area * base.b1 + (3 * c * (area - a * c) + c**3) * base.b2
    assert reserve < UNITS
    volume = 3 * c * c * (area - a * c) + Q(7 * c**4, 8)

    def cost(l, u):
        return dot(l, base.vector(l, u))

    prefix = (
        reserve
        + volume * base.factor
        + sum(
            cost(l, u)
            for l, u in [
                (original, bridge),
                (exit_body, exit_body),
                (exit_body, early),
                ((631, 25, 8), middle),
            ]
        )
    )
    ordinary = [
        ceil(prefix + fee)
        for fee in [
            cost((631, 13, 4), (12000000, 8174, 3360)),
            base.plain((630, 5, 2), (1001323000, 37750, 11800)),
            base.plain((630, 10, 1), (1001449000, 50250, 12000)),
            base.rescaled(630, 5),
        ]
    ]
    print("ordinary ceilings", ordinary)
    assert max(ordinary) == 144284559326448903530667467322159471855 < B

    def up(v):
        return tuple(ceil(z / UNITS) for z in v)

    exit_fee = base.vector(exit_body, exit_body)
    fixed = [
        exit_fee,
        add(exit_fee, base.vector((1147, 44, 12), early)),
        add(exit_fee, base.vector((624, 18, 5), middle)),
        tuple(base.factor * z / 4 for z in base.gradient((a, b, c))),
    ]
    print("fixed vectors", list(map(up, fixed)))
    endpoints = []
    for h in (7, 631):
        residual = (1826 - h, 85, 35)
        high = graph_vector(residual, (1950, 92, 38))
        low = graph_vector((1826 - h, 85, 29), bridge)
        assert all(
            0 < y < x for row in [low, *fixed] for x, y in zip(high, row, strict=True)
        )
        price = base.rescaled(h, 6)
        bound = (
            UNITS * (1 + dot(up(high), residual) + dot(up(exit_fee), (h, 7, 3))) + price
        )
        endpoints.append((high[0], low[0], bound))
        print("height", h, up(high), up(low), "total", bound, "slack", B - bound)
    assert endpoints[0][:2] == endpoints[1][:2]
    assert [v[-1] for v in endpoints] == [
        154033575581378004501610916985224810008,
        152287547077760629980094208794030552344,
    ]
    assert max(v[-1] for v in endpoints) < B == 154095187621958656428822154526901524485


def main():
    if not __debug__:
        raise RuntimeError("This verifier requires Python assertions")
    theta = Q(k * n, A)
    b1 = 2 * theta + 1
    b2 = 3 * theta**2 + b1
    with patch.multiple(
        base, A=A, ORDER_TWO=SECOND, theta=theta, b1=b1, b2=b2, factor=4 * k**3 + 2 * b2
    ):
        second_order()
        prices()
        base.check(A)
        base.signed(minimum=29655)
    print("first failure at least", n - A + 1)


if __name__ == "__main__":
    argparse.ArgumentParser(description=__doc__, allow_abbrev=False).parse_args()
    main()
