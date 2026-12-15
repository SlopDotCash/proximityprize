#!/usr/bin/env python3
"""Check new regimes using (index residual, last, second, zeroth, scalar, rank),
marked jet moments, alternative Brion direction. Probe small cases by maximizing v."""

import argparse

if __name__ == "__main__":
    argparse.ArgumentParser(description=__doc__, allow_abbrev=False).parse_args()

import itertools
from fractions import Fraction as F
from functools import cache
from math import ceil, comb
from random import Random

from probe_mca_quarter_cleared import A, H, K, L, U, V, W, cleared_price, m, q, rows
from probe_mca_quarter_interval_checks import lattice
from probe_mca_quarter_intervals import D, k, n

assert __debug__


@cache
def pop2(W, L, V, H, U, K, T):
    box = [(0, W), (0, W // 2), (0, L), (0, V), (0, H)]
    base = [
        ((1, 2, 3, 0, 0, 0), W),
        ((1, 1, 1, 1, 0, 0), V),
        ((1, 1, 1, 1, 1, 0), H),
        ((0, 1, 2, 0, 0, 0), U),
        ((0, 1, 1, 0, 0, 0), K),
        ((1, 2, 2, 0, 0, 0), T),
    ]
    return lattice(box + [(0, 0)], base), lattice(
        box + [(1, V)], base + [((-1, -1, -1, -1, 0, 1), 0)]
    )


@cache
def R2(m, W, L, H, U, K, T):
    if m <= 0:
        return 0
    box = [(0, W), (0, L), (0, W // 2), (0, m - 1), (0, H), (1, m)]
    base = [
        ((0, 0, 0, 1, 0, 1), m),
        ((1, 3, 2, 0, 0, 0), W),
        ((-1, -2, -1, 1, 1, 0), H - W),
        ((0, 2, 1, 0, 0, 0), U),
        ((0, 1, 1, 0, 0, 0), K),
        ((-1, -1, 0, 0, 0, 0), T - W),
    ]
    sub = [((0, 3, 1, 0, 0, 1), W), ((0, 1, 0, -2, 0, 1), L), ((0, 0, 0, -3, 0, 1), 0)]

    def add(a, b, c, r, val, n):
        sub.append(((a, b, c, 0, 0, r), val))
        if T < W:
            sub.append(((a, b - n, c, 0, 0, r), val + n * (T - W)))

    add(0, 4, 2, 1, W + L, 1)
    add(-3, 9, 6, 4, 3 * W, 6)
    add(-2, 7, 4, 3, 2 * W + L, 4)
    add(-2, 1, 0, 1, L, 2)
    add(-3, 0, 0, 1, 0, 3)
    for x, y, z in [(2, 0, U), (4, 2, 2 * U), (3, 1, U + L), (2, 2, 2 * K), (2, 1, K + L)]:
        sub.append(((0, x, y, -1, 0, 1), z))
        add(-1, x, y, 1, z, 1)
        add(-1, 3 + x, 2 + y, 2, W + z, 2)
    return lattice(box, base, sub)


def small():
    rand = Random(11321).randrange
    for _ in range(20):
        W = rand(5, 18)
        L = rand(W // 3 + 1)
        U = rand(W + 1)
        K = rand(W // 2 + 1)
        T = rand(1, W + 1)
        m = rand(4, 20)
        V = m + W
        H = V + 3
        M = J = R = 0
        for l in range(L + 1):
            for j in range(min(K - l, U - 2 * l, (W - 3 * l) // 2) + 1):
                for i in range(min(W - 3 * l, T - 2 * l) - 2 * j + 1):
                    e = W - 3 * l - 2 * j - i
                    E = min(e, T - 2 * l - 2 * j - i)
                    a = U - j - 2 * l
                    b = K - j - l
                    f = L - l
                    for s in range(V - i - j - l + 1):
                        t = i + j + l + s
                        G = max(
                            v
                            + min(
                                2 * v,
                                v + f,
                                2 * a,
                                a + f,
                                j + a,
                                2 * b,
                                b + f,
                                i + 2 * (E - v),
                                i + E - v + f,
                                i + e - v + j,
                            )
                            for v in range(min(s, E) + 1)
                        )
                        M += H + 1 - t
                        J += t * (H + 1 - t)
                        R += (H + 1 - t) * max(m - s - G, 0)
        assert (M, J) == pop2(W, L, V, H, U, K, T) == q.pop(W, L, V, H, U, K, T)
        assert R == R2(m, W, L, H, U, K, T) == q.rg(m, W, L, H, U, K, T)
    print("20 arbitrary small boxes agree", flush=True)


def new(tau, T):
    for idx in (5, 6):
        _, _, _, hl, hu, _, _, _, _, _, _, _, i, _ = rows[idx]
        M, J = pop2(W, L, V, H, U, K, T)
        assert (M, J) == q.pop(W, L, V, H, U, K, T)
        worst = []
        for h in (hl, hu):
            P, Q = pop2(W - 4, L - 1, V - 11, H - h, U - 2, K - 1, T - tau)
            assert (P, Q) == q.pop(W - 4, L - 1, V - 11, H - h, U - 2, K - 1, T - tau)
            for g in range(6 + ceil(F(m, i)) + 1):
                y = m + i * (6 - g)
                c = R2(y, W, L, H, U, K, T) - R2(y - g, W - 4, L - 1, H - h, U - 2, K - 1, T - tau)
                for x in (11 * D, 14 * D):
                    f = (M - P) * ((m + 6 * i) * A - i * (x + A - D)) + P * x - D * (J - Q) - n * c
                    worst.append((f // (m * (M - P)), g, h, x))
        print("independent", idx, tau, min(worst), flush=True)
        assert min(worst)[0] > 0


def count4(a, b, c):
    assert a >= b >= c
    # sum over l power of jet 2; i is power of jet 1, j=i+l
    ans = 0
    for l in range(c // 2 + 1):
        u = c - 2 * l
        # remaining width (b-j+1)(2a+2-b-j)/2
        x, y = b + 1 - l, 2 * a + 2 - b - l
        ans += x * y * (u + 1) - (x + y) * u * (u + 1) // 2 + u * (u + 1) * (2 * u + 1) // 6
    assert ans % 2 == 0
    return ans // 2


def direction():
    u = H + 211 * L, V + 10 * L, W + L
    # Even powers. Small explicit terms certify leading coefficient algebraically
    # in a universal chamber by polynomial continuation; avoid huge t enumeration.

    def diff4(t, shift):
        # On each l parity-free interval above, sum a cubic up to c//2 by Newton.
        a, b, c = (t * r - s for r, s in zip((211, 10, 2), shift))
        assert a > b > c >= 2

        def row(l):
            v = c - 2 * l
            x, y = b + 1 - l, 2 * a + 2 - b - l
            return (
                x * y * (v + 1) - (x + y) * v * (v + 1) // 2 + v * (v + 1) * (2 * v + 1) // 6
            ) // 2

        r = [row(l) for l in range(4)]
        s = 0
        for j in range(4):
            s += r[0] * comb(c // 2 + 1, j + 1)
            r = [y - x for x, y in itertools.pairwise(r)]
        return s

    zero = (0, 0, 0)
    for t in [10, 21, 89]:
        assert diff4(t, zero) == count4(211 * t, 10 * t, 2 * t)
    vec = [diff4(t, zero) - diff4(t, u) for t in range(10**10, 10**10 + 7)]
    for j in range(3):
        vec = [y - x for x, y in itertools.pairwise(vec)]
    print("third differences", vec)
    assert len(set(vec)) == 1
    print("caps", u, "cost", vec[0] * (k + 4) ** 3)
    assert vec[0] * (k + 4) ** 3 == cleared_price(rows[5])


if __name__ == "__main__":
    direction()
    small()
    new(4, W)
