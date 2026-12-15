#!/usr/bin/env python3
"""Common graph verification for mca-graph-components.md."""

import argparse

if __name__ == "__main__":
    argparse.ArgumentParser(description=__doc__, allow_abbrev=False).parse_args()

from fractions import Fraction as Q
from math import ceil

from probe_mca_mixed_orders import B, D, at, caprow, k, n, pol2, profile, vol

if not __debug__:
    raise RuntimeError("This verifier requires assertions.")
A = 731521000
primary = (6600, 3013, 1431, 16450000)


def third(m, H, W, L, tail=None, *, agreements=A):
    V = (m * agreements - 1) // D
    src = rank = cnt = 0
    for t in range(V + 1):
        X = min(t, W) if tail is None else min(t, W, tail + V - t)
        N, R = at(m, W, L, t, X)
        cnt += (H + 1 - t) * N
        src += (H + 1 - t) * N * (m * agreements - D * t)
        rank += (H + 1 - t) * R
    print("third", m, (H, V, W, L), cnt, src, rank, src - n * rank)
    assert src > n * rank
    return (H, V, W, L), src - n * rank


def pop(h, v, w, ell):
    # Sum h+1-t through t=v, for every positive-jet triple.
    total = 0
    for l0 in range(ell + 1):
        for j in range((w - 3 * l0) // 2 + 1):
            for i in range(w - 3 * l0 - 2 * j + 1):
                x = i + j + l0
                y = min(h, v)
                if y >= x:
                    total += (y + 1 - x) * (2 * h + 2 - x - y) // 2
    return total


corners = [(1351, 1, 3, 1), (28, 28, 3, 1), (3, 3, 9, 1)]
F = (3500, 87, 34, 8)
H = (7500, 183, 71, 15)
C = (1350, 27, 8, 2)


def main():
    P, s = profile(A, primary)
    print("second", P, s)
    assert s > 0
    h, v, w, a = P
    assert third(64, 3500, 34, 8, 21)[0] == F
    caps, s = third(135, 7500, 71, 15)
    assert caps == H
    for g in corners:
        N = sum(pop(*(x - i * y for x, y in zip(H, g))) for i in range(1, 16))
        print("corner", g, N, N * (A - D), s - N * (A - D))
        assert N * (A - D) < s
    q = w + 1
    d2 = vol(h, v, q, a + 1)
    d1 = 3 * q * (h * (2 * v - q) - v * v) + q**3
    d0 = 2 * h * v - v * v
    u = Q(2 * k * n, A)
    E = ceil(4 * h + (d1 + d2) * (u * u + u + 1) + d0 * (u + 1))
    # The product of the two proper restrictions fits one base hyperplane.
    assert all(
        x <= y
        for x, y in zip(
            (F[0] + H[0], F[1] + H[1], F[2] + H[2], F[2] // 2 + H[2] // 2), (h, v, q, a + 1)
        )
    )
    R = (H[3] + F[3] - 1 + 3) * d2 * k * k
    print("D2,D1,D0,E,R", d2, d1, d0, E, R)
    U = (h + ((w + 1) // 2), v + ceil(w / 2), w, 0)
    assert H[0] >= H[1] >= H[2] >= 3 * H[3]
    for f in [F, C]:
        assert f[0] > f[1] > f[2] >= 3 * f[3] + 2 and f[3] >= 2
        co = caprow(f) + [pol2(f, (0, 0, 0, 1))]
        print("mixed linear coefficients", f, *co)
        assert min(co) > 0
    prices = [24 * F[0] * F[1] * (F[2] + 2) ** 2, pol2(F, F), pol2(F, H), pol2(C, U)]
    print("U", U, "prices", *prices)
    cost = E + R + sum(ceil(p) * k**3 for p in prices)
    print("cost, budget, slack", cost, B, B - cost)
    assert cost <= B
    print("A,safe,failure >=", A, n - A, n - A + 1)


if __name__ == "__main__":
    main()
