#!/usr/bin/env python3
"""Exact replay of the half-rate four-cap comparison in mca-four-caps.md."""

import argparse
from fractions import Fraction as Q
from math import ceil, comb
from unittest.mock import patch

import probe_mca_infinity_determinant as infinity
import probe_mca_pooled_degrees as base
from probe_mca_infinity_determinant import (
    B, D, UNITS, add, dot, graph, graph_vector, j5, k, n,
)

A = 731465952
SECOND = (1208000, 552260, 260891, 138552000000)
V = 1645853
PRIMARY = 1851
AXES = tuple(tuple(int(i == j) for i in range(4)) for j in range(4))


def new_rounds():
    for H, w in [(PRIMARY, 0), (1873, 35), (1902, 34)]:
        caps = (H, 92, 38, 10, 20, 18, 35, 116)
        assert (68 * A - 1) // D == 92
        N, J, R = base.small(68, *caps)
        assert base.pop(*caps) == N
        net = 68 * A * N - D * J - n * R
        if w:
            assert (w + 2) // 3 == 12 and 38 < 2 * w
            assert (68 * A - 1 - 12 * D) // D == 80
            net -= (A - D) * base.pop(H - 12, 80, 38 - w, 9, 18, 17, 32, 104)
        print("new round", H, N, J, R, net)
        assert net > 0


def second_order():
    m, W, L, H = SECOND
    assert (m * A - 1) // D == V
    x, j, t, c, r = base.i, base.j, base.ell, base.s, base.c
    rows = [
        c + t - H, j - x, x - t, t + 2 * x - 3 * V + 2 * m,
        x + j - W, x + 2 * j - 3 * L, r - x - j,
    ]
    bill = base.count(
        [(0, W), (0, L), (0, V), (0, H), (1, W), (0, 0)], [f.b() for f in rows]
    )
    direct = 0
    for a in range(W + 1):
        top = min(a, L, W - a, (3 * L - a) // 2)
        end = min(V, 3 * V - 2 * m - 2 * a)
        assert top >= 0 and end >= a
        direct += ((top + 1) * a + top * (top + 1) // 2) * (
            (end - a + 1) * (2 * H + 2 - a - end) // 2
        )
    assert bill == direct
    dims, raw = base.profile(A, SECOND)
    assert dims == (H, V, W, L)
    assert base.second(A, *SECOND, correction=2 * bill) == raw
    assert raw + 2 * bill == 17902683743001623429831562417830 > 0
    print("index", bill, "corrected surplus", raw + 2 * bill)


def clipped_volume(point, overflow):
    h, d, w, j = point
    q = 2 * w - 3 * j
    if overflow:
        # Add back the part with negative third exponent.
        b, v = 2 * q - w, Q(w + q, 3)
        return Q(120, 324) * b**3 * (
            h * d - Q(d**2, 2) - h * v + v**2 / 2 + (h - v) * b / 8 + 7 * b**2 / Q(720)
        )
    v = Q(w, 3)
    return Q(120, 72) * q**3 * (
        h * d - Q(d**2, 2) - h * v + v**2 / 2 - (h - v) * q / 8 + q**2 / Q(80)
    )


def derivative(f):
    # The fifth-degree error is constant in the other directions.
    return (8 * (f(1) - f(-1)) - f(2) + f(-2)) / 12


def clip_price(T, E, g, u, overflow):
    def value(y, z):
        x = add(add(T, (1, 1, 4, 3), -y), E, z)
        return derivative(
            lambda a: derivative(
                lambda b: clipped_volume(add(add(x, g, a), u, b), overflow)
            )
        ) / 20

    def at(y):
        return derivative(lambda z: value(y, z))

    start = Q(1, 2) if overflow else Q(0)
    return value(1, 0) + (1 - start) * (at(start) + 4 * at((1 + start) / 2) + at(1)) / 6


def lattice(T, E, g, u, offset):
    """Mixed finite difference on the actual cylinder count."""
    def size(caps, r):
        h, d, w, j = caps
        return base.count(
            [(0, h), (0, d), (0, w), (0, j), (0, j // 2), (0, r)],
            [
                ((1, 1, 1, 1, 1, 1), h),
                ((0, 1, 1, 1, 1, 1), d),
                ((0, 0, 1, 2, 3, 4), w),
                ((0, 0, 0, 1, 2, 3), j),
            ],
        )

    def value(m, n):
        y = tuple(6 * (m * a + n * b) for a, b in zip(T, E, strict=True))
        r = 6 * (m + n)
        return (
            size(y, r) - size(add(y, g, -1), r)
            - size(add(y, u, -1), r) + size(add(y, add(g, u), -1), r)
        )

    return Q(
        sum(
            (-1)**(3-i) * comb(3, i) * (value(offset+i, offset+1) - value(offset+i, offset))
            for i in range(4)
        ),
        6**4,
    )


def high_price(a, w):
    g = (a, 85, w, 18)
    u = (1873 if w == 35 else 1902, 92, 38, 20)
    T = (a - 1, 84, 33, 17)
    E = (a, 85, 36, 19)
    assert (a - 1) * (k + 16) >= n - A + 1 and (k + 16) % 48 == 0 and 7 * a < k

    def mixed(x):
        return (
            graph(T[:3], E[:3], x[:3], u[:3])
            - clip_price(T, E, x, u, False)
            + clip_price(T, E, x, u, True)
        )

    v = tuple(mixed(x) for x in AXES)
    assert min(v) > 0
    z = dot(v, g)
    assert z == mixed(g) == lattice(T, E, g, u, 3) == lattice(T, E, g, u, 5)
    boundary = 2 * base.b2 * j5((a, 85, 37), g[:3], u[:3])
    print("four caps", w, a, "mixed", z, "vector", v)
    return (k + 16)**3 * z + boundary


def prices():
    original = (PRIMARY, 92, 38)
    exit_body = (1154, 51, 15)
    early = (5000, 231, 94)
    middle = (154000, 1907, 784)
    bridge = (2250, 114, 46)
    a, b, c = (PRIMARY, 92, 40)
    area = b * (2 * a - b)
    reserve = 24 * a + area * base.b1 + (3 * c * (area - a * c) + c**3) * base.b2
    assert reserve < UNITS
    volume = 3 * c * c * (area - a * c) + Q(7 * c**4, 8)

    def cost(l, u):
        return dot(l, base.vector(l, u))

    prefix = (
        reserve + volume * base.factor + cost(original, bridge)
        + cost(exit_body, exit_body) + cost(exit_body, early)
        + cost((631, 25, 8), middle)
    )
    ordinary = [
        ceil(prefix + fee) for fee in [
            cost((631, 13, 4), (12000000, 8174, 3360)),
            base.plain((630, 5, 2), (1001323000, 37750, 11800)),
            base.plain((630, 10, 1), (1001449000, 50250, 12000)),
            base.rescaled(630, 5),
        ]
    ]
    print("ordinary ceilings", ordinary)
    assert max(ordinary) < B
    exit_fee = base.vector(exit_body, exit_body)
    fixed = [
        exit_fee,
        add(exit_fee, base.vector((1147, 44, 12), early)),
        add(exit_fee, base.vector((624, 18, 5), middle)),
        tuple(base.factor * z / 4 for z in base.gradient((a, b, c))),
    ]
    single = (631, 7, 3)
    assert cost(single, single) < 474 * UNITS
    for h in (7, 631):
        residual = (PRIMARY - h, 85, 35)
        replacement = graph_vector((residual[0], 85, 33), (1950, 92, 38))
        lower = graph_vector((residual[0], 85, 29), bridge)
        envelope = tuple(max(v) for v in zip(replacement, lower, strict=True))
        assert all(0 < y <= x for row in fixed for x, y in zip(replacement, row, strict=True))
        survivor = base.rescaled(h, 6)
        low = ceil(
            UNITS + dot(envelope, residual) + dot(exit_fee, (h, 7, 3)) + survivor
        )
        print("low", h, low, "envelope", [ceil(x / UNITS) for x in envelope])
        assert low < B
        for w in (34, 35):
            high = ceil(475 * UNITS + high_price(residual[0], w) + survivor)
            print("high", h, w, high, "slack", B - high)
            assert high < B


def main():
    argparse.ArgumentParser(description=__doc__, allow_abbrev=False).parse_args()
    if not __debug__:
        raise RuntimeError("This certificate requires assertions")
    theta = Q(k * n, A)
    b1 = 2 * theta + 1
    b2 = 3 * theta**2 + b1
    with patch.multiple(
        base, A=A, ORDER_TWO=SECOND, theta=theta, b1=b1, b2=b2, factor=4*k**3 + 2*b2
    ):
        new_rounds()
        second_order()
        with patch.object(infinity, "A", A):
            prices()
        base.check(A)
        base.signed(minimum=29650)
    print("first failure at least", n - A + 1)


if __name__ == "__main__":
    main()
