#!/usr/bin/env python3
"""Exact counts and independent checks for mca-small-surfaces.md."""

import argparse

if __name__ == "__main__":
    argparse.ArgumentParser(description=__doc__, allow_abbrev=False).parse_args()

from fractions import Fraction as Q
from itertools import permutations, product
from math import ceil, comb

import probe_mca_graph_components as gg
from probe_mca_capped_rank import rank, source
from probe_mca_mixed_orders import B, D, k, n, pol2, profile

if not __debug__:
    raise RuntimeError("Enable assertions")
A = 731470000
m, W, L, H = primary = 100000, 45717, 21597, 1723000000
V = (m * A - 1) // D


def independent_primary():
    # Direct j sum. Cubic polynomial summed by four finite differences.
    def sm(i, j, f, step=1):
        b = (j - i) // step + 1
        if b <= 0:
            return 0
        x, y, z, t = (f(i + r * step) for r in range(4))
        return (
            b * x
            + comb(b, 2) * (y - x)
            + comb(b, 3) * (z - 2 * y + x)
            + comb(b, 4) * (t - 3 * z + 3 * y - x)
        )

    def sig(t):
        return (H + 1 - t) * (m * A - D * t - n * (m - t))

    def tail(z):
        return (H + 1 - V) * z * (z + 1) // 2 + (z - 1) * z * (z + 1) // 6

    result = 0
    for j in range(L + 1):
        M = min(W - j, 3 * L - 2 * j)
        result += sm(j, M, lambda t, j=j: (t - j + 1) * sig(t)) + (M - j + 1) * sm(M + 1, V, sig)
        y = L - j
        u = M - j
        b = min(3 * y, y + 2 * (W - 2 * L))
        r = V - m - M
        assert r + 3 * y >= 0 and y <= b <= u
        neg = sm(max(0, (-r) // 3 + 1), y, lambda q, r=r: tail(r + 3 * q))
        neg += sum(
            sm(y + i, b, lambda q, r=r, y=y: tail(r + 2 * q + (3 * y - q) // 2), 2) for i in (1, 2)
        )
        neg += sm(b + 1, u, lambda q, r=r, u=u: tail(r + u + q))
        result -= n * neg
    # Moving row clip summed directly at each t by prefixing rank counts.
    Y = m + W - V
    psi = [(z // 3 + 1) * (2 * z - 3 * (z // 3)) // 2 for z in range(3 * Y + 2)]
    sums = [0]
    for z in psi:
        sums.append(sums[-1] + z)
    for t in range(V - 2 * Y + 1, V + 1):
        a = W - (3 * V - 2 * m - t) // 2
        z = m + W - t
        result += (H + 1 - t) * (
            n * (sums[z + 1] - sums[z - a + 1] - a * psi[z - a])
            - a * (a + 1) // 2 * (m * A - D * t)
        )
    return result


def mixed(*args):
    # Quartic polarization both by mixed differences and by averaging permutations.
    def poly(h, v, w):
        return 24 * w * w * (2 * h * v - v * v - h * w) + 7 * w**4

    a = sum(
        (-1) ** sum(s) * poly(*(sum(t * x for t, x in zip(s, v)) for v in zip(*args)))
        for s in product((0, 1), repeat=4)
    )
    b = sum(
        (48 * x[0] * y[1] - 24 * x[1] * y[1] - 24 * x[0] * y[2] + 7 * x[2] * y[2]) * z[2] * t[2]
        for x, y, z, t in permutations(args)
    )
    assert a == b
    return Q(a, 192)


def pop(C):
    h, v, w, l = C
    assert h >= v >= w >= 3 * l >= 0
    b = source(2, w, l, 2 * v + 1, h)
    N = source(2, w, l, 2 * v + 2, h) - b
    J = ((2 * v + 1) * N - b) // 2
    return N, J


F = (3500, 91, 35, 8)
Q1 = (7500, 183, 71, 15)
Q2 = (28000, 436, 158, 36)


def sub(C, c, i=1):
    return tuple(x - i * y for x, y in zip(C, c))


def check_signed():
    # Cross-check the most delicate instance via the capped Brion rank
    # and generating-function source, independent of the C++ verifier's histogram.
    h, d, w, l, q0 = 781, 19, 5, 1, 409
    c = (h, d, w, l)
    N, J = pop(Q2)
    assert (N, J, rank(480, 158, 36, 28000)) == (1145677641286, 289991102330364, 268502920632037)
    P, j = pop(sub(Q2, c))
    b = N - P

    def R(q, C):
        return rank(q, C[2], C[3], C[0]) if q > 0 else 0

    def cost(g):
        q, r = divmod(q0 * b - g * P, b)

        def diff(t):
            return R(t, Q2) - R(t - g, sub(Q2, c))

        return (b - r) * diff(q) + r * diff(q + 1), g

    val, g = max(cost(g) for g in range((q0 * b + P - 1) // P))
    slack = (b * q0 * A - P * (A - D) - D * (J - j)) * b - val * n
    print(
        "independent tight instance",
        c,
        "q0, g, scaled slack, normalized floor",
        q0,
        g,
        slack,
        slack // b**2,
    )
    assert (g, slack // b**2) == (14, 8875)


def main():
    P0, s = profile(A, primary)
    assert s > 0 and independent_primary() == s
    print("primary", P0, s)
    assert gg.third(67, 3500, 35, 8, 22, agreements=A)[0] == F
    caps, s = gg.third(135, 7500, 71, 15, agreements=A)
    assert caps == Q1
    N, J = pop(Q1)
    assert s == 135 * A * N - D * J - n * rank(135, 71, 15, 7500, 183)
    for c in [(1351, 1, 3, 1), (29, 29, 3, 1), (3, 3, 9, 1)]:
        p = sum(gg.pop(*sub(Q1, c, i)) for i in range(1, 16))
        print("corner", c, p, s - (A - D) * p)
        assert s > (A - D) * p
    P = (H, V, W + 1)
    T = (3500, 91, 36)
    Z = tuple(x + y + z for x, y, z in zip(P, T, Q2))
    Y = (1349, 27, 2)
    direct = (3500, 91, 38)
    for h, v, w in (P, T, Z, Y, direct):
        assert h >= v >= w and w % 2 == 0
    a = mixed(P, T, T, T) + mixed(T, T, T, T)
    b = 26 * mixed(P, T, T, Z) + 44 * mixed(P, T, T, T)
    u = Q(2 * k * n, A)
    # At most V vertical coefficient chains and one fixed coefficient chain plus F.
    e = H + (V + 2) * 3500 + ceil((a + b) * (1 + u + u * u))
    terms = [
        4 * mixed(direct, direct, direct, direct),
        pol2(F, F),
        pol2(F, Q1),
        8 * pol2((1350, 28, 8, 2), Q2),
        mixed(P, Y, Y, Y),
    ]
    total = e + sum(ceil(x * k**3) for x in terms[:4]) + ceil(terms[4] * (k + 4) ** 3)
    print("P,T,Z,Y", P, T, Z, Y)
    print("base, lifted, reserve", a, b, e)
    print("multipliers", *terms)
    print("total, budget, spare", total, B, B - total)
    print("A, safe through, failure at least", A, n - A, n - A + 1)
    assert total == 146693966637918204315878441313623232356 <= B
    check_signed()


if __name__ == "__main__":
    main()
