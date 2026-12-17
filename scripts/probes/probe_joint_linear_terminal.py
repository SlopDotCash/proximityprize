#!/usr/bin/env python3
"""Exact controls for simultaneously retaining last and combined jet caps.

Standard library only; explicit errors survive Python -O. This verifies
lattice coefficients, recurrence support bounds, and the literal terminal
fee. The geometric degree and nonjoint persistence argument is written in
joint-linear-terminal.md; this is not a standalone MCA closure claim.
"""

import argparse
from fractions import Fraction as F
from itertools import product


def require(value, message):
    if not value:
        raise ArithmeticError(message)


# 120 times five-dimensional volume, H>=V>=W>=2U.
TERMS = [
    (30, (1, 1, 1, 2)),
    (-35, (1, 1, 0, 3)),
    (-15, (1, 0, 2, 2)),
    (20, (1, 0, 1, 3)),
    (-F(25, 8), (1, 0, 0, 4)),
    (-15, (0, 2, 1, 2)),
    (F(35, 2), (0, 2, 0, 3)),
    (5, (0, 0, 3, 2)),
    (-10, (0, 0, 2, 3)),
    (F(15, 2), (0, 0, 1, 4)),
    (-F(47, 16), (0, 0, 0, 5)),
]


def derivative(body, direction):
    result = F(0)
    for coefficient, exponent in TERMS:
        for j, value in enumerate(direction):
            if exponent[j] and value:
                term = coefficient * exponent[j] * value
                for i, x in enumerate(body):
                    term *= x ** (exponent[i] - (i == j))
                result += term
    return result


def closed_numerator(a, b, h, d, z):
    cross = b * h + a * d - b * d
    if z == 2:
        return 9457 - 4392 * a - 600 * b * b - 677 * h + 1200 * a * b + 232 * cross
    if z == 3:
        return 22680 - 11104 * a - 1488 * b * b - 2000 * h + 2976 * a * b + 704 * cross
    require(z == 4, "linear index-eight combined class")
    return 29024 - 14528 * a - 1920 * b * b - 2784 * h + 3840 * a * b + 992 * cross


def count(H, V, W, L, U):
    """Exact count by two loops and independent sums of 1,i,i^2."""
    if min(H, V, W, L, U) < 0:
        return 0
    V = min(V, H)
    out = 0
    for ell in range(min(L, V, W // 3, U // 2) + 1):
        for j in range(min(V - ell, (W - 3 * ell) // 2, U - 2 * ell) + 1):
            m = min(W - 3 * ell - 2 * j, V - ell - j)
            v = V - ell - j
            h = H + 1 - ell - j
            numerator = (m + 1) * (v + 1) * (2 * h - v)
            numerator -= (1 + 2 * h) * m * (m + 1) // 2
            numerator += m * (m + 1) * (2 * m + 1) // 6
            require(numerator % 2 == 0, "integral summed layer")
            out += numerator // 2
    return out


def raw_count(H, V, W, L, U):
    return sum(
        H + 1 - s - i - j - ell
        for ell in range(L + 1)
        for j in range(V + 1)
        for i in range(V + 1)
        for s in range(V + 1)
        if s + i + j + ell <= min(V, H)
        and i + 2 * j + 3 * ell <= W
        and j + 2 * ell <= U
    )


def controls():
    raw = 0
    for H, V, W, L, U in [
        (H, V, W, L, U)
        for H in (5, 8)
        for V in (3, 5)
        for W in (4, 7)
        for L in (1, 2)
        for U in (2, 3, 4)
    ]:
        require(
            count(H, V, W, L, U) == raw_count(H, V, W, L, U),
            "independent lattice count",
        )
        raw += 1
    identities = 0
    # Both sides are polynomials of degree <=2 in a,b,h,d. A full
    # three-point grid therefore determines their equality exactly.
    for a, b, h, d, z in product(
        range(20, 23), range(10, 13), range(21, 24), range(11, 14), (2, 3, 4)
    ):
        body = (a, b, 6, z - 1)
        g = (h, d, 8, z)
        value = derivative(body, g)
        if z >= 3:
            value -= derivative((a - 1, b - 1, 3, z - 3), (h - 1, d - 1, 5, z - 2))
        require(
            value / 5 == F(closed_numerator(a, b, h, d, z), 8),
            "determining-grid polynomial identity",
        )
        identities += 1
    lattices = 0
    for a, b, h, d, z in [
        (a, b, a + 1, b + 1, z)
        for a, b in [(20, 10), (23, 12), (29, 15)]
        for z in (2, 3, 4)
    ]:
        for residue in range(6):
            values = []
            for r in range(12 + residue, 12 + residue + 48, 6):
                C = (r * a, r * b, 6 * r, r, (z - 1) * r)
                shifted = (C[0] - h, C[1] - d, C[2] - 8, C[3] - 1, C[4] - z)
                values.append(count(*C) - count(*shifted))
            for _ in range(4):
                values = [y - x for x, y in zip(values, values[1:])]
            target = F(closed_numerator(a, b, h, d, z), 8)
            require(
                all(F(v, 6**4) == target for v in values),
                "exact quartic Hilbert difference",
            )
            lattices += 1
    support = 0
    # Check the original-letter and separant support shifts underlying
    # the recurrence, on every monomial in several nontrivial cap bodies.
    for h, d, z in [(7, 5, 2), (8, 6, 3), (9, 7, 4)]:
        for scalar, s, i, j, ell in product(
            range(h + 1), range(d + 1), range(9), range(5), range(2)
        ):
            t = s + i + j + ell
            w = i + 2 * j + 3 * ell
            u = j + 2 * ell
            if scalar + t > h or t > d or w > 8 or u > z:
                continue
            if ell:
                S = (scalar + t - 1, t - 1, w - 3, u - 2, 0)
                require(
                    all(x <= y for x, y in zip(S, (h - 1, d - 1, 5, z - 2, 0))),
                    "separant support",
                )
            # D0 preserves total and jet degree, adds <=1 index/combined
            # degree, and adds at most one U3 exponent.
            for src, dst in [(s, 0), (i, 1), (j, 2)]:
                if src:
                    delta_u = 0 if dst == 0 else 1
                    out = (scalar + t, t, w + 1, u + delta_u, ell + (dst == 2))
                    require(
                        all(x <= y for x, y in zip(out, (h, d, 9, z + 1, 2))),
                        "D0 support",
                    )
            support += 1
    k = 2**26
    h = 526
    d = 23
    a = h - 1
    b = d - 1
    numerator = max(closed_numerator(a, b, h, d, z) for z in (2, 3, 4))
    fee = ((k + 2) ** 4 * numerator + 7) // 8
    require(fee == 145313422057709322409026597347434767744, "literal production fee")
    old = 147328133715504688506395356766801942110
    require(fee < old, "strict terminal saving")
    print(
        "PASS raw counts",
        raw,
        "grid identities",
        identities,
        "quartic lattice checks",
        lattices,
        "support monomials",
        support,
    )
    print("index-eight fee", fee, "old", old, "saving", old - fee)


if __name__ == "__main__":
    argparse.ArgumentParser(description=__doc__, allow_abbrev=False).parse_args()
    controls()
