#!/usr/bin/env python3
"""Exact complementary linear terminal classes and signed dense-class sections.
Reuses the repository's explicit-error lattice kernel for production ranks.
Independent lattice controls below use only elementary integer layer sums.
"""

import argparse
from fractions import Fraction as F
from functools import cache
from itertools import product
from math import ceil

if __package__:
    from . import probe_sixteenth_separant_sections as c
else:
    import probe_sixteenth_separant_sections as c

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
SOURCE = (2000000000, 154154, 59797, 12529, 25012)
# Actual index, degree, dense combined degree, slope, upper delta/D.
SECTIONS = [
    (7, 28, 4, 1500, 29),
    (8, 24, 4, 1600, 25),
    (9, 17, 5, 1600, 19),
    (9, 18, 5, 1600, 19),
]


def derivative(v, g):
    ans = F(0)
    for coefficient, e in TERMS:
        for j in range(4):
            if not e[j]:
                continue
            term = coefficient * e[j] * g[j]
            for i, x in enumerate(v):
                term *= x ** (e[i] - (i == j))
            ans += term
    return ans


def quartic(a, b, h, d, w, z):
    c.require(a > b >= w - 2 and w - 2 >= 2 * (z - 1) > 0, "main chamber")
    val = derivative((a, b, w - 2, z - 1), (h, d, w, z))
    if z >= 4:
        c.require(b - 1 >= w - 5 >= 2 * (z - 3) > 0, "tail chamber")
        val -= derivative((a - 1, b - 1, w - 5, z - 3), (h - 1, d - 1, w - 3, z - 2))
    return val / 5


@cache
def sparse_complement(k, A, h, d, w, dense_z):
    b = max(d - 1, w - 1, 6)
    a = max(h - 1, b + 1, (c.n - A + k) // k)
    c.require(k * a >= c.n - A + 1, "scalar persistence")
    values = [quartic(a, b, h, d, w, z) for z in range(2, dense_z)]
    c.require(values and min(values) > 0, "positive complementary degree")
    return ceil((k + 2) ** 4 * max(values))


def lattice(H, V, W, L, U):
    if min(H, V, W, L, U) < 0:
        return 0
    V = min(V, H)
    out = 0
    for ell in range(min(L, V, W // 3, U // 2) + 1):
        for j in range(min(V - ell, (W - 3 * ell) // 2, U - 2 * ell) + 1):
            m = min(W - 3 * ell - 2 * j, V - ell - j)
            v = V - ell - j
            h = H + 1 - ell - j
            value = (
                (m + 1) * (v + 1) * (2 * h - v)
                - (1 + 2 * h) * m * (m + 1) // 2
                + m * (m + 1) * (2 * m + 1) // 6
            )
            c.require(value % 2 == 0, "integral layer")
            out += value // 2
    return out


def controls():
    checks = 0
    for H, V, W, L, U in product((5, 8), (3, 5), (4, 7), (1, 2), (2, 3, 4)):
        raw = sum(
            H + 1 - s - i - j - ell
            for s, i, j, ell in product(range(V + 1), repeat=4)
            if s + i + j + ell <= min(H, V)
            and ell <= L
            and i + 2 * j + 3 * ell <= W
            and j + 2 * ell <= U
        )
        c.require(raw == lattice(H, V, W, L, U), "independent raw population")
        checks += 1
    coefficients = 0
    for w, dense in ((7, 4), (8, 4), (9, 5)):
        for z in range(2, dense):
            for h, d in ((12, 8), (16, 10)):
                b = max(d - 1, w - 1, 6)
                a = max(h - 1, b + 1)
                for residue in range(6):
                    vals = []
                    for m in range(8 + residue, 8 + residue + 36, 6):
                        v = (m * a, m * b, m * (w - 2), m, m * (z - 1))
                        shifted = (v[0] - h, v[1] - d, v[2] - w, v[3] - 1, v[4] - z)
                        vals.append(lattice(*v) - lattice(*shifted))
                    for _ in range(4):
                        vals = [v - u for u, v in zip(vals, vals[1:])]
                    expected = quartic(a, b, h, d, w, z) * 6**4
                    c.require(
                        all(v == expected for v in vals),
                        "quartic coefficient on every residue",
                    )
                    coefficients += 1
    # Every remaining monomial class is retained, including z=2.
    support = 0
    for w, dense in ((7, 4), (8, 4), (9, 5)):
        for s, i, j, ell in product(
            range(7), range(w + 1), range(w // 2 + 1), range(2)
        ):
            if s + i + j + ell > 6 or i + 2 * j + 3 * ell > w:
                continue
            z = j + 2 * ell
            c.require(z <= (w + 1) // 2, "actual combined class exhaustion")
            if ell:
                c.require((i + 2 * j) <= w - 3 and j <= z - 2, "separant support")
            support += 1
    # f=U3^3+U0 at (U1,U2,U3)=(1,1,1): T=-2*U1/U3.
    # The omitted f_333 contribution makes the quadratic graph formula false.
    S = F(3)
    R = F(1)
    C0 = F(6)
    T = F(-2)
    actual = S * (-2 + 2 * (-R / S))
    quadratic_formula = -C0 - T * T
    c.require(
        actual == -8 and quadratic_formula == -10 and actual != quadratic_formula,
        "cubic graph negative control",
    )
    print("PASS cubic guard: actual -8, invalid quadratic recurrence -10", flush=True)
    print(
        "PASS complementary controls",
        checks,
        "raw populations",
        coefficients,
        "quartic residue coefficients",
        support,
        "support monomials",
        flush=True,
    )


def verify_sections(A):
    H, V, W, L, U = SOURCE
    q0 = 60320
    fees = {}
    tested = 0
    minimum = None
    for w, d, z, i, upper in SECTIONS:
        c.require(
            H - 1350 >= max(V, q0 + W) and max(H, q0 * A) < c.P,
            "affine and characteristic chamber",
        )
        c.require(
            (q0 - i) * A + i * c.D - i * upper * c.D > 0,
            "positive marking throughout the finite window",
        )
        orders = range((q0 + i - 1) // i + 1)
        outer = [c.rankj(q0 - i * g, W, L, H, U) for g in orders]
        N, J = c.population(H, V, W, L, U)
        for h in (d, 1350):
            Np, Jp = c.population(H - h, V - d, W - w, L - 1, U - z)
            E = N - Np
            c.require(
                E > 0 and Np - i * E >= 0,
                "positive quotient and nonnegative delta slope",
            )
            values = [
                outer[g] - c.rankj(q0 - (i + 1) * g, W - w, L - 1, H - h, U - z)
                for g in orders
            ]
            c.require(min(values) >= 0 and values[-1] == 0, "complete contact tail")
            K = max(values)
            M = (q0 - i) * A + i * c.D - i * d * c.D
            value = E * M + Np * d * c.D - c.D * (J - Jp) - c.n * K
            c.require(value > 0, ("signed dense section", w, d, z, h, value))
            margin = F(value, (q0 - i) * E)
            minimum = margin if minimum is None else min(minimum, margin)
            tested += len(values)
        c.require(
            (c.k + 1) * (1350 - 1) >= c.n - A + 1 and d >= w + 1 and w >= 5,
            "section persistence and caps",
        )
        fees[w, d] = c.plain_price(c.k, (1350, d, w), (H, V, W))
        print(
            "dense section",
            w,
            d,
            z,
            "slope",
            i,
            "window",
            (d * c.D, upper * c.D),
            "regular fee",
            fees[w, d],
            flush=True,
        )
    print(
        "PASS dense sections contact/height checks",
        tested,
        "least normalized margin",
        minimum,
        flush=True,
    )
    return fees


if __name__ == "__main__":
    argparse.ArgumentParser(description=__doc__, allow_abbrev=False).parse_args()
    controls()
    verify_sections(213590000)
