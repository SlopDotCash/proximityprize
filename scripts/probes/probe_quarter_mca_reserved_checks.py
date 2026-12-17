#!/usr/bin/env python3
"""Independent lattice coordinates and degree accounting for the quarter certificate."""

import argparse
from fractions import Fraction as F
from itertools import combinations, pairwise
from math import ceil, comb

import probe_quarter_mca_reserved as main
import probe_mca_quarter_mixed_checks as alt
from probe_mca_hilbert_cuts import mixed5

assert __debug__


def exceptional_other():
    a, b, c = 2120, 121, 54
    theta = F(main.k * main.n, main.A)
    b1 = 2 * theta + 1
    b2 = 3 * theta**2 + b1
    p0 = b * (2 * a - b)
    p1 = 3 * c * p0 - 3 * a * c * c + c**3
    p4 = 3 * c * c * p0 - 3 * a * c**3 + F(7 * c**4, 8)
    result = ceil(24 * a + p4 * (4 * main.k**3 + 2 * b2) + p1 * b2 + p0 * b1)
    assert (result, b2) == main.exceptional()
    return result, b2


def prefix_other(s):
    """Use the factored polar form and backward suffix sums, not a running maximum."""
    vectors, residuals = [], []
    for j, (entry, aux) in enumerate(zip(main.ENTRIES, main.AUX, strict=True)):
        residual = tuple(x - y for x, y in zip(entry, s, strict=True))
        c = residual[2] + 2
        b = max(residual[1], c + 1)
        a = max(residual[0], b + 1, 8)
        factor = 4 * main.k**3 + (2 * exceptional_other()[1] if j == 0 else 0)
        vector = tuple(F(mixed5((a, b, c), e, aux), 4320) * factor for e in main.UNITS)
        assert min(vector) > 0
        vectors.append(vector)
        residuals.append(residual)
    total = F(0)
    for axis in range(3):
        # A degree unit available only before round j takes the best earlier price.
        e = [r[axis] for r in residuals] + [0]
        for j in range(3):
            assert e[j] >= e[j + 1]
            total += (e[j] - e[j + 1]) * max(v[axis] for v in vectors[: j + 1])
    return exceptional_other()[0] + ceil(total)


def simplex_max(cost, caps):
    """Enumerate exact vertices of r>=0, suffix sums<=caps in dimension three."""
    import sympy as sp

    rows = [
        ((-1, 0, 0), 0),
        ((0, -1, 0), 0),
        ((0, 0, -1), 0),
        ((1, 1, 1), caps[0]),
        ((0, 1, 1), caps[1]),
        ((0, 0, 1), caps[2]),
    ]
    best = F(0)
    for chosen in combinations(rows, 3):
        matrix = sp.Matrix([a for a, b in chosen])
        if matrix.det() == 0:
            continue
        point = tuple(F(x) for x in matrix.inv() * sp.Matrix([b for a, b in chosen]))
        if all(sum(x * y for x, y in zip(a, point)) <= b for a, b in rows):
            best = max(best, sum(x * y for x, y in zip(cost, point)))
    return best


def accounting():
    # Symbolic equality checks every mixed coefficient, including padded bodies.
    import sympy as sp

    a, b, c, x, y, z, r, s, t = sp.symbols("a b c x y z r s t")
    P = (360 * (2 * a * b - b * b) * c**3 - 330 * a * c**4 + 85 * c**5) / 216
    derivative = (
        sum(
            v * sp.diff(sum(u * sp.diff(P, j) for u, j in zip((x, y, z), (a, b, c))), i)
            for v, i in zip((r, s, t), (a, b, c))
        )
        / 20
    )
    assert sp.expand(derivative - mixed5((a, b, c), (x, y, z), (r, s, t)) / 4320) == 0
    tested = 0
    for w in range(3, 6):
        for d in range((w + 2) // 3, 37):
            for h in range(d, 626):
                shape = (h, d, w)
                assert prefix_other(shape) == main.prefix(shape)
                tested += 1
    assert tested == 64360
    assert prefix_other((0, 0, 0)) == main.prefix((0, 0, 0))
    # Check that the envelope actually is the sharp LP bound for each coordinate.
    boundary = main.LO - 1
    for shape in (
        (0, 0, 0), (boundary, 11, 4), (main.LO, 11, 4),
        (main.HI, 11, 4), (625, 36, 5), (625, 36, 3),
    ):
        vectors, residuals = main.prices(shape)
        optimum = sum(
            simplex_max([v[j] for v in vectors], [g[j] for g in residuals]) for j in range(3)
        )
        assert main.exceptional()[0] + ceil(optimum) == main.prefix(shape)
    # Direct formula, independently expanded at the adjacent heights.
    for h in (boundary, main.LO):
        a, b = h - 1, 10
        P4 = 24 * a * b - 12 * b * b - 24 * a + 14
        zeros = (28 * b - 23) * a - 14 * b * b + 11
        fee = ceil(F(P4 * (main.k + 4) ** 4) - F(zeros * (main.k - 1) ** 4, 6))
        assert fee == main.direct(h, 11, 4)
        total = fee + prefix_other((h, 11, 4))
        assert (total <= main.B) == (h == boundary)
        print("independent direct boundary", h, total, "spare", main.B - total, flush=True)
    print("independent prefix profiles", tested, "LP coordinates", 18, flush=True)


def cleared_degree():
    """Third finite difference of an exact shifted four-coordinate population."""
    a, b, c = main.HI - 1, 10, 2
    direction = (main.H + a * main.L, main.V + b * main.L, main.W + main.L)

    def population(t, shift):
        x, y, z = [t * g - v for g, v in zip((a, b, c), shift)]
        assert x > y > z > 10 and z % 2 == 0

        def layer(j):
            r = z - 2 * j
            u, v = y - j + 1, 2 * x + 2 - y - j
            return (
                (r + 1) * u * v - (u + v) * r * (r + 1) // 2 + r * (r + 1) * (2 * r + 1) // 6
            ) // 2

        vals = [layer(j) for j in range(5)]
        total = 0
        for d in range(4):
            total += vals[0] * comb(z // 2 + 1, d + 1)
            vals = [v - u for u, v in pairwise(vals)]
        assert vals == [0]
        return total

    diffs = [population(t, (0, 0, 0)) - population(t, direction) for t in range(10**12, 10**12 + 6)]
    for _ in range(3):
        diffs = [v - u for u, v in pairwise(diffs)]
    assert len(set(diffs)) == 1
    assert diffs[0] * (main.k + 4) ** 3 == main.cleared_fee()
    print("independent cleared degree", diffs[0], flush=True)


def production():
    # Different variables, marked first moment and Brion specialization 103 vs 101.
    def size(*args):
        value = alt.sizes(*args)
        assert value == main.prior.sizes(*args)
        return value

    def rank(*args):
        value = alt.local(*args)
        assert value == main.prior.local(*args)
        return value

    main.critical(size, rank)
    main.uniform_checks(size, rank)
    cleared_degree()


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--only", choices=("accounting", "production", "small"))
    args = parser.parse_args()
    if args.only in (None, "small"):
        alt.check()
    if args.only in (None, "production"):
        production()
    if args.only in (None, "accounting"):
        accounting()
