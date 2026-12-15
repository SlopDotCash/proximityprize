#!/usr/bin/env python3
"""Check the half-rate MCA proof at 731,250,500 agreements."""

import argparse
from fractions import Fraction as F
from math import ceil, comb
from unittest.mock import patch

import probe_mca_pooled_degrees as base
import probe_mca_separant_checks as fast

from probe_mca_pooled_degrees import B, D, k, n

A = 731250500
height = 750
top = 13
layers = 24
m = 4000
H = 30_000_000_000
V, W, J, X = 5448, 1829, 864, 1448


def pop(H, V, W, L):
    # Sum each parity by fourth differences. See mca-universal-chart.md.
    if min(H, V, W, L) < 0:
        return 0
    if H < V or V < W:
        return base.pop(H, V, W, L)

    def total(a, b, sign, off, ell):
        if a > b:
            return 0

        def term(x):
            return (
                (sign * x + off) * (V - x - ell + 1) * (2 * H + 2 - V - x - ell)
            ) // 2

        u, v, w, z = [term(a + d) for d in range(4)]
        n = b - a + 1
        return (
            n * u
            + comb(n, 2) * (v - u)
            + comb(n, 3) * (w - 2 * v + u)
            + comb(n, 4) * (z - 3 * w + 3 * v - u)
        )

    def layer(l):
        u = W - 3 * l
        return total(0, u // 2, 1, 1, l) + total(u // 2 + 1, u, -1, u + 1, l)

    z = 0
    for par in (0, 1):
        num = (min(L, W // 3) - par) // 2 + 1
        vals = [layer(par + 2 * i) for i in range(min(5, num))]
        for d in range(len(vals)):
            z += vals[0] * comb(num, d + 1)
            vals = [v - u for u, v in zip(vals, vals[1:])]
    return z


def stages():
    specs = [
        ("Primary", 68, 2600, 38, 10, (21, 18, 35, 116), []),
        (
            "Bridge",
            84,
            3100,
            46,
            12,
            (26, 22, 43, 143),
            [(1651, 1, 3), (70, 70, 3), (7, 7, 19)],
        ),
        ("Early", 170, 5000, 94, 23, (), [(751, 1, 3), (29, 29, 3), (4, 4, 10)]),
        ("Middle", 1400, 1200000, 784, 196, (), [(2, 2, 5), (14, 14, 3)]),
        ("Last", 7500, 100000000, 4178, 1042, (), [(8, 8, 4)]),
    ]
    for (name, q, h, w, l, extra, corners), v_cap in zip(
        specs, (92, 114, 231, 1906, 10215), strict=True
    ):
        v = (q * A - 1) // D
        assert v == v_cap
        N, T, R = (base.small if extra else base.ordinary)(q, h, v, w, l, *extra)
        assert N == base.pop(h, v, w, l, *extra)
        gain = q * A * N - D * T - n * R
        losses = [0]
        for h0, d0, w0 in corners:
            debit = 0
            for i in range(1, min(l, w // w0, h // h0) + 1):
                d = max(4, d0) if name == "Bridge" else d0
                newv = (q * A - 1 - i * D * d - (i - 1) * (A - D)) // D
                tail = tuple(
                    a - i * b
                    for a, b in zip(extra, (2, 1, 3, d0)[: len(extra)], strict=True)
                )
                debit += (A - D) * (base.pop if tail else pop)(
                    h - i * h0, newv, w - i * w0, l - i, *tail
                )
            losses.append(debit)
        print(name, v, gain - max(losses), (gain - max(losses)) // (q * N), flush=True)
        assert gain > max(losses), (name, losses)


def index_four():

    def data(p):
        box, rows = base.space(*p)
        I = base.count(box + [(1, p[2])], rows + [(base.r - base.index).b()])
        return (*base.moments(*p), I)

    for d, b, slope in zip(
        range(2, 8), (3, 3, 3, 4, 5, 5), (778, 758, 737, 725, 695, 670), strict=True
    ):
        cap = (10**9, 27250, 9650, 2290, 5200) if d == 5 else (10**9, 27250, 9700, 2100)
        N, J0, I = data(cap)
        vals = []
        for h in (d, height):
            small = tuple(
                x - y for x, y in zip(cap, (h, d, 4, 1, 2)[: len(cap)], strict=True)
            )
            R, T, i = data(small)
            dim = N - R
            assert dim > 0 and R >= slope * dim, (d, h, R // dim)
            q = 19750 if d == 6 else 20000
            for g in range(d + 5):
                z = q + slope * (b - g)
                loss = base.rank(z, *cap) - base.rank(z - g, *small)
                val = (
                    dim * ((q + slope * b) * A - slope * (A - D))
                    + (R - slope * dim) * max(d, 4) * D
                    - D * (J0 - T)
                    + 2 * (I - i - 4 * R)
                    - n * loss
                )
                assert val > 0 and z > 0 and loss >= 0, (d, h, g, val // (q * dim))
                vals.append((val // (q * dim), h, g))
        print("index four", d, min(vals), flush=True)


def prices():
    tau = F(k * n, A)
    b1 = 2 * tau + 1
    b2 = 3 * tau**2 + b1
    factor = 4 * k**3 + 2 * b2
    a, b, c = 2600, 92, 40
    v = b * (2 * a - b)
    lower = ceil(
        24 * a
        + v * b1
        + (3 * c * (v - a * c) + c**3) * b2
        + factor * fast.vol((a, b, c), 4)
    )
    G = (1650, 69, 18)

    def charge(l, u):
        l0 = (l[0], l[1], l[2] + 2)
        assert l[0] > l[1] > l[2] + 2 and 7 * l[0] < k and k * l[0] >= n - A + 1
        val = ceil(
            factor
            * fast.diff(lambda y: fast.diff(lambda t: fast.vol(t, 5), y, u), l0, l)
            / 20
        )
        assert val == base.charge(l, u)
        return val

    def section(y, u):
        val = ceil((k + 4) ** 3 * fast.diff(lambda t: fast.vol(t, 4), y, u) / 4)
        assert val == base.plain(y, u)
        return val

    with patch.multiple(base, A=A, factor=factor):
        prefix = [
            lower,
            charge((2600, 92, 38), (3100, 114, 46)),
            charge(G, G),
            charge(G, (5000, 231, 94)),
            charge((height, 28, 9), (1200000, 1907, 784)),
        ]
        last = [
            charge((height, 13, 4), (100000000, 10215, 4178)),
            section((height - 1, 6, 2), (10**9 + (height - 1) * 2290, 40990, 11990)),
            section(
                (height - 1, top - 1, 1),
                (H + (height - 1) * layers, V + (top - 1) * layers, W),
            ),
        ]
    tot = sum(prefix) + max(last)
    print(
        "prefix", prefix, sum(prefix), "final", last, "maximum", tot, "slack", B - tot
    )
    assert tot < B
    print("safe", n - A, "first failure at least", n + 1 - A)


if __name__ == "__main__":
    argparse.ArgumentParser(description=__doc__, allow_abbrev=False).parse_args()
    if not __debug__:
        raise RuntimeError("Enable assertions")
    assert 54065 * m > (731270000 - A) * (m + layers * 5)
    assert n + 1 - A == 342491325
    for w in range(20):
        for ell in range(8):
            assert pop(25, 21, w, ell) == base.pop(25, 21, w, ell)
    prices()
    stages()
    index_four()
