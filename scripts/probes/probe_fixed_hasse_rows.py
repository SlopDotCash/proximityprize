#!/usr/bin/env python3
# SPDX-License-Identifier: MIT OR Apache-2.0
"""Exact controls for FixedHasseRows and FixedHasseDeterminant.

Ranks are computed evidence, not a substitute for the universal Lean theorem.
No floating point, random sampling, or network access. Peak matrices: 108 x 325.
"""
from fractions import Fraction
from math import comb

P2 = 2**30 * (2 * 2**128 + 13) + 1


def indices(s):
    return [(a, b) for b in range(s + 1) for a in range(s + 1 - b)]


def entry(point, order, exponent):
    x, y = point
    a, b = order
    i, j = exponent
    if a > i or b > j:
        return 0
    return comb(i, a) * comb(j, b) * x**(i - a) * y**(j - b)


def matrix(points, orders, s):
    return [[entry(point, order, exponent) for exponent in indices(s)]
            for point, q in zip(points, orders) for order in indices(q - 1)]


def rank_mod(rows, prime):
    """Exact modular row reduction; supplied moduli are known prime benchmarks."""
    a = [[v % prime for v in row] for row in rows]
    rank = 0
    for col in range(len(a[0]) if a else 0):
        pivot = next((i for i in range(rank, len(a)) if a[i][col]), None)
        if pivot is None:
            continue
        a[rank], a[pivot] = a[pivot], a[rank]
        inverse = pow(a[rank][col], -1, prime)
        a[rank] = [(v * inverse) % prime for v in a[rank]]
        for i in range(rank + 1, len(a)):
            scale = a[i][col]
            if scale:
                a[i] = [(x - scale * y) % prime for x, y in zip(a[i], a[rank])]
        rank += 1
        if rank == len(a):
            break
    return rank


def rank_rational(rows):
    """Independent column-basis elimination over exact rational numbers."""
    pivots = {}
    for column in zip(*rows):
        v = list(map(Fraction, column))
        for i, b in sorted(pivots.items()):
            scale = v[i]
            v = [x - scale * y for x, y in zip(v, b)]
        i = next((i for i, x in enumerate(v) if x), None)
        if i is not None:
            scale = v[i]
            pivots[i] = [x / scale for x in v]
    return len(pivots)


def collinear_rank(orders, s):
    # At transverse order b, the remaining x-jets have multiplicities (q_i-b)+.
    return sum(min(sum(max(q - b, 0) for q in orders), max(s - b + 1, 0))
               for b in range(max(orders, default=0)))


def check():
    cases = 0
    for prime in (5, 101, P2):
        for p in range(1, 5):
            for q in range(1, 5):
                points, orders = [(i, 0) for i in range(p)], [q] * p
                for s in (p * q - 1, p * q - 2):
                    if s < 0:
                        continue
                    rows = matrix(points, orders, s)
                    expected = collinear_rank(orders, s)
                    assert rank_mod(rows, prime) == expected
                    if prime == 5 and p * q <= 8:
                        assert rank_rational(rows) == expected
                    if s == p * q - 1:
                        assert expected == p * comb(q + 1, 2)
                    else:
                        assert expected == p * comb(q + 1, 2) - (1 if p >= 2 else q)
                    cases += 1
    for orders in ((1, 2, 3), (2, 3, 4)):
        for points in ([(0, 0), (1, 0), (2, 0)], [(0, 0), (1, 2), (2, 1)]):
            rows = matrix(points, orders, sum(orders) - 1)
            expected = sum(comb(q + 1, 2) for q in orders)
            assert rank_mod(rows, P2) == rank_rational(rows) == expected
            cases += 1
    # Positive controls where ordinary derivatives would lose factorials.
    for points in ([(0, 0), (1, 0), (0, 1)], [(0, 0), (1, 0), (0, 1), (1, 1)]):
        rows = matrix(points, [3] * len(points), 3 * len(points) - 1)
        assert rank_mod(rows, 2) == len(points) * 6
        cases += 1
    # Largest q admitted for three anchors at the written degree-24 P2 level.
    rows = matrix([(0, 0), (1, 0), (2, 0)], [8] * 3, 24)
    assert rank_mod(rows, P2) == 108
    rows = matrix([(0, 0), (1, 0), (2, 0)], [7] * 3, 24)
    assert rank_mod(rows, P2) == 84
    # Exact characteristic-independent relation, reducing mod any field.
    rows = matrix([(0, 0), (1, 0), (2, 0)], [2] * 3, 4)
    relation = [3, 1, 0, 0, 4, 0, -3, 1, 0]
    assert all(sum(c * v for c, v in zip(relation, column)) == 0 for column in zip(*rows))
    assert rank_rational(rows) == rank_mod(rows, P2) == 8
    print(f"PASS: {cases} exact rank controls; P2 degree-24 ranks 108/108 (q=8), 84/84 (q=7).")
    print("Sharp control: p=3, q=2, degree=4 has rank 8/9; relation", relation)
    # Relevance to the existing written quarter-rate peak (j,b)=(3,105).
    # These are conditional prices: the geometric height is NOT proved here.
    n, e, d, h = 2**30, 534425000, 2**28 - 1, 4762450266467
    t, miss = n - e, e // 500000 + 1
    s, a, heads, b = 24, 17, 3, 105
    prices = []
    for q in range(1, 9):
        fixed = heads * comb(q + 1, 2)
        weight = heads * q * (q - 1) * (q + 1) // 3
        gap = (a * comb(s + 2, 2) * t - comb(a + 2, 3) * n
               - s * (s + 1) * (s + 2) // 3 * d - a * fixed * miss
               - weight * (t - miss - d))
        if gap > 0:
            numerator = (comb(s + 2, 2) - fixed) * (a * (2 * b - 1) * n + s * h)
            price = 4 * b - 2 + 2 * s * b + (numerator + gap - 1) // gap
            prices.append((price, q))
    assert prices[0] == (75448, 1) and min(prices) == (68381, 7)
    print("CONDITIONAL context only: quarter-rate level (24,17), q=1 price 75448; q=7 price 68381.")
    # Local contact, global degree and translation checked using polynomial arithmetic.
    import sympy as sy
    X, U, V, A, B = sy.symbols("X U V A B")
    checked = 0
    for i, j in indices(5):
        for a, b in indices(3):
            explicit = entry((A, B), (a, b), (i, j))
            coeff = sy.Poly((A + U)**i * (B + V)**j, U, V).coeff_monomial(U**a * V**b)
            assert sy.expand(explicit - coeff) == 0
            if explicit != 0:
                d = 3
                actual = sy.Poly(explicit.subs({A: (X - 7) * (X + 2)**2,
                                               B: (X - 7) * (X**2 + 1)}), X)
                assert actual.degree() + (a + b) * d <= (i + j) * d
                assert actual.rem(sy.Poly((X - 7)**max(i + j - a - b, 0), X)).is_zero
            checked += 1
    print(f"PASS: {checked} independent symbolic Hasse, degree and contact checks.")


if __name__ == "__main__":
    check()
