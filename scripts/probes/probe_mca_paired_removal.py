#!/usr/bin/env python3
"""Replay the paired-factor argument in mca-paired-removal.md."""

from argparse import ArgumentParser
from fractions import Fraction as Q
from math import ceil
from unittest.mock import patch

import probe_mca_infinity_determinant as infinity
import probe_mca_pooled_degrees as base
from probe_mca_infinity_determinant import (
    B, D, UNITS, add, dot, graph, graph_vector, j5, k, n,
)

import probe_mca_four_caps as four
from probe_mca_four_caps import AXES, PRIMARY, clip_price, lattice

A = 731465951
SECOND = (1210000, 553175, 261323, 139126000000)
V = 1648578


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
    assert raw + 2 * bill > 0
    print("index", bill, "corrected surplus", raw + 2 * bill)


def high_price(a, w):
    g = (a, 85, w, 18)
    u = (1866 if w == 35 else 1895, 85, 35, 18)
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
    # A proper section for the survivor, plus the other factor on common zeros.
    alternate = ceil(prefix + cost(single, original) + cost(single, (1950, 92, 38)))
    assert alternate < B
    # Common zeros. Use the small chain on the open and the full embedding
    # on two exceptional boundaries. Pay for both at the same time.
    common = (
        4*k**3*j5((631, 7, 5), single, original)
        + 2*base.b2*j5((1851, 92, 40), single, original)
    )
    print("alternate", alternate, "common zeros", ceil(common))
    assert common < 5000*UNITS
    for h in (7, 631):
        residual = (PRIMARY - h, 85, 35)
        replacement = graph_vector((residual[0], 85, 33), (1943, 85, 35))
        lower = graph_vector((residual[0], 85, 29), bridge)
        envelope = tuple(max(v) for v in zip(lower, *fixed, strict=True))
        assert all(0 < y <= x for row in fixed for x, y in zip(replacement, row, strict=True))
        survivor = base.rescaled(h, 6)
        low = ceil(
            UNITS + dot(envelope, residual) + dot(exit_fee, (h, 7, 3)) + survivor
        )
        print("low", h, low, "envelope", [ceil(x / UNITS) for x in envelope])
        assert low < B
        # A single high removal leaves at most five units of index.
        assert all(x >= y for x, y in zip(replacement[:2], lower[:2], strict=True))
        mid = ceil(
            5001*UNITS + dot(replacement, residual) + dot(exit_fee, (h, 7, 3))
            + 5*max(0, lower[2]-replacement[2]) + survivor
        )
        print("middle", h, mid)
        assert mid < B
        for w in (34, 35):
            high = ceil(5475 * UNITS + high_price(residual[0], w) + survivor)
            print("high", h, w, high, "slack", B - high)
            assert high < B


def main():
    ArgumentParser(description=__doc__, allow_abbrev=False).parse_args()
    if not __debug__:
        raise RuntimeError("This certificate requires assertions")
    theta = Q(k * n, A)
    b1 = 2 * theta + 1
    b2 = 3 * theta**2 + b1
    with patch.multiple(
        base, A=A, ORDER_TWO=SECOND, theta=theta, b1=b1, b2=b2, factor=4*k**3 + 2*b2
    ):
        with patch.object(four, "A", A):
            four.new_rounds()
        second_order()
        with patch.object(infinity, "A", A):
            prices()
        base.check(A)
        base.signed(minimum=29650)
    print("first failure at least", n - A + 1)


if __name__ == "__main__":
    main()
