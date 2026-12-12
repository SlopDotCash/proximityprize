#!/usr/bin/env python3
"""Alternate lattice coordinates and fixed-cap obstructions for quarter-rate MCA."""

import random
from fractions import Fraction as F
from functools import cache
from math import ceil

import probe_mca_quarter_intervals as extra
from probe_mca_quarter_intervals import (
    A,
    D,
    brion,
    joint,
    n,
    popz,
    rankj,
    rows,
    uniform,
)


def lattice(box, base, sub=()):
    return brion(box, base, list(sub), k=103)


assert __debug__


@cache
def R(m, W, L, H, U, K):
    if m <= 0:
        return 0
    # e,l,j,s,c,r. i=W-e-3l-2j.
    box = [(0, W), (0, L), (0, W // 2), (0, m - 1), (0, H), (1, m)]
    base = [
        ((0, 0, 0, 1, 0, 1), m),
        ((1, 3, 2, 0, 0, 0), W),
        ((-1, -2, -1, 1, 1, 0), H - W),
        ((0, 2, 1, 0, 0, 0), U),
        ((0, 1, 1, 0, 0, 0), K),
    ]
    sub = [
        ((0, 3, 1, 0, 0, 1), W),
        ((0, 4, 2, 0, 0, 1), W + L),
        ((-3, 9, 6, 0, 0, 4), 3 * W),
        ((-2, 7, 4, 0, 0, 3), 2 * W + L),
        ((-2, 1, 0, 0, 0, 1), L),
        ((-3, 0, 0, 0, 0, 1), 0),
        ((0, 1, 0, -2, 0, 1), L),
        ((0, 0, 0, -3, 0, 1), 0),
    ]
    for x, y, z in [(2, 0, U), (4, 2, 2 * U), (3, 1, U + L), (2, 2, 2 * K), (2, 1, K + L)]:
        sub.extend(
            [
                ((0, x, y, -1, 0, 1), z),
                ((-1, x, y, 0, 0, 1), z),
                ((-1, 3 + x, 2 + y, 0, 0, 2), W + z),
            ]
        )
    return lattice(box, base, sub)


@cache
def nj(W, L, V, H, U, K):
    # direct population and sum by marking one jet
    box = [(0, W), (0, W // 2), (0, L), (0, V), (0, H)]
    base = [
        ((1, 2, 3, 0, 0, 0), W),
        ((1, 1, 1, 1, 0, 0), V),
        ((1, 1, 1, 1, 1, 0), H),
        ((0, 1, 2, 0, 0, 0), U),
        ((0, 1, 1, 0, 0, 0), K),
    ]
    return lattice(box + [(0, 0)], base), lattice(
        box + [(1, V)], base + [((-1, -1, -1, -1, 0, 1), 0)]
    )


def small():
    rng = random.Random(815)
    for _ in range(24):
        W = rng.randrange(4, 18)
        L = rng.randrange(W // 3 + 1)
        U = rng.randrange(W + 1)
        K = rng.randrange(W // 2 + 1)
        m = rng.randrange(4, 18)
        V = m + W
        H = V + 2
        r = N = J = 0
        for l in range(L + 1):
            for j in range(min(K - l, U - 2 * l, (W - 3 * l) // 2) + 1):
                for i in range(W - 3 * l - 2 * j + 1):
                    e = W - i - 2 * j - 3 * l
                    f = L - l
                    a = U - j - 2 * l
                    b = K - j - l
                    for s in range(V - l - j - i + 1):
                        t = s + i + j + l
                        N += H + 1 - t
                        J += t * (H + 1 - t)
                        gain = 0
                        for v in range(min(e, s) + 1):
                            gain = max(
                                gain,
                                v
                                + min(
                                    2 * v,
                                    v + f,
                                    2 * a,
                                    a + f,
                                    j + a,
                                    2 * b,
                                    b + f,
                                    i + 2 * (e - v),
                                    i + e - v + f,
                                    i + e - v + j,
                                ),
                            )
                        r += max(0, m - s - gain) * (H + 1 - t)
        assert r == R(m, W, L, H, U, K) == extra.rg(m, W, L, H, U, K, W)
        assert (N, J) == nj(W, L, V, H, U, K) == extra.pop(W, L, V, H, U, K, W)
    print(
        "24 small arbitrary joint cases by explicit feasible v, population and degree checks passed",
        flush=True,
    )


def check():
    for name, m, W, L, H, U, ts in uniform:
        v = (m * A - 1) // D
        r = R(m, W, L, H, U, W)
        assert r == rankj(m, W, L, H, U) and nj(W, L, v, H, U, W) == popz(W, L, v, H, U)
        print(name, r, flush=True)
    for idx, (K, z) in joint.items():
        w, d, du, hl, hu, lo, hi, W, L, H, U, V, i, b = rows[idx]
        m = 100000
        vals = []
        assert d == du == lo == 11 and w == 4
        N, J = nj(W, L, V, H, U, K)
        assert (N, J) == extra.pop(W, L, V, H, U, K, W)
        for h in (hl, hu):
            p, q = nj(W - 4, L - 1, V - d, H - h, U - 2, K - z)
            assert (p, q) == extra.pop(W - 4, L - 1, V - d, H - h, U - 2, K - z, W - 4)
            for g in range(b + ceil(F(m, i)) + 1):
                t = m + i * (b - g)
                c = R(t, W, L, H, U, K) - R(t - g, W - 4, L - 1, H - h, U - 2, K - z)
                for x in [lo * D, hi * D]:
                    f = (N - p) * (m * A + i * (5 * A + D - x)) + p * x - D * (J - q) - n * c
                    vals.append((f // (m * (N - p)), h, x, g, f))
        print(idx, min(vals), flush=True)
        assert min(vals)[0] > 0


m, W, L, H, V = 100000, 85500, 25100, 100000000, 176500
h, d, w = 165, 11, 4


def prove(A, U, K, expected, blocks):
    def nj(t):
        x, y, z, h0, u = W - 4 * t, L - t, V - d * t, H - h * t, U - 2 * t
        if K:
            return extra.pop(x, y, z, h0, u, K - t, x)
        return popz(x, y, z, h0, u)

    N, J = nj(0)
    p, j = nj(1)
    dim = N - p

    def rank(t, q):
        x, y, h0, u = W - 4 * t, L - t, H - h * t, U - 2 * t
        if K:
            return extra.rg(q, x, y, h0, u, K - t, x)
        return rankj(q, x, y, h0, u)

    def cost(g, i):
        q = m + i * (6 - g)
        return rank(0, q) - rank(1, q - g)

    b = dim * (d * D - D - 5 * A)
    C = dim * m * A + p * d * D - D * (J - j)
    assert b > 0
    lim = (C - n * cost(6, 0) - 1) // b
    assert lim == expected
    print("A U K", A, U, K, "max slope passing g=6", lim, flush=True)
    print("margins at lim", [(C - b * lim - n * cost(g, lim)) // (dim * m) for g in [6, 7]])
    covered = 0
    r = lim
    while r >= 0:
        blocks -= 1
        c = cost(7, r)
        l = max(0, ceil(F(C - n * c, b)))
        assert l <= r and C - n * c - b * l <= 0
        print("g=7 slopes", l, r, (C - n * c - b * l) // (m * dim))
        covered += r - l + 1
        r = l - 1
    assert covered == lim + 1 and blocks == 0


if __name__ == "__main__":
    small()
    prove(485665000, 49000, None, 4566, 10)
    prove(485660000, 49100, 40200, 4583, 12)
    check()
