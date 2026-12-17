#!/usr/bin/env python3
"""Exact arithmetic for mca-fiber-compression.md. No geometric hypotheses are tested."""

from fractions import Fraction as Q
from itertools import pairwise
from math import comb

B = 154095187621958656428822154526901524485
N = 2**30


def shadow_bounds() -> None:
    for ratio, t, q in [(Q(6, 7), 119, 4), (Q(15, 16), 112, 3), (Q(5, 4), 92, 0)]:
        max_count = 512 / (7 * ratio) + 34
        assert t <= max_count < t + 1
        bound = N * comb(t + q, (t + q) // 2) // comb(t + q, q)
        assert bound < B
        print(f"d/m >= {ratio}, t={t}, q={q} gives at most {bound} labels")


def local_entropy() -> None:
    # r = 1/9. Use log(2) > 2/3 and a dyadic upper bound on the exponential.
    assert Q(12, 9) - Q(17, 2) < -7
    assert Q(3, 256) < Q(1, 81)
    assert 12 * Q(1, 128) < Q(2, 9)
    # r = 1/2, r = 1. Power inequalities avoid logarithm approximations.
    assert Q(177, 1000) ** 2 > Q(1, 32)
    assert Q(1177, 1000) ** 4 < 2
    assert Q(11314, 1000) ** 2 > 128
    assert Q(12314, 1000) ** 8 < 2**29
    # On the upper interval, 1/6 <= 2^(12r-17/2) <= 12.
    for y in [Q(1, 6), Q(12)]:
        assert 144 * Q(2, 3) * y / (1 + y) ** 2 > 2


def entropy_bounds() -> None:
    assert 23 / (Q(121, 256) - Q(1, 3)) < 166
    # Breakpoints of the lower envelope L of the three Wronskian bounds.
    lines = [(Q(2, j + 2), j * j + 2 * j - 1) for j in (2, 3, 4)]
    vertices = (0, 70, 135, 166)
    for i, (lo, hi) in enumerate(pairwise(vertices)):
        for t in (lo, hi):
            assert lines[i][0] * t + lines[i][1] == min(a * t + b for a, b in lines)
    for t in vertices:
        height = min(a * t + b for a, b in lines)
        # At a vertex the objective is (1-z)(c+z*b). Check all extrema.
        c = Q(29, 8) * height - Q(95, 64) * t
        b = t - height
        points = [Q(0), Q(1)]
        if b > 0:
            vertex = (b - c) / (2 * b)
            if 0 <= vertex <= 1:
                points.append(vertex)
        top = max((1 - z) * (c + b * z) for z in points)
        assert top < Q(97, 2)
        print(f"t={t}, log2 of set count is at most {top}")


def separation() -> None:
    # f(s,u) increases in u for s>=8 and u<=1.
    assert 129 * 8 > 4 * 256
    # For u=1/2 and s<=83 it decreases with s. Above 83, u=s/166.
    assert Q(113, 512) * 8 > 1
    assert Q(113, 512 * 83) - Q(1, 2 * 83**2) > Q(1, 400)
    assert Q(3, 4 * 8 * 256) > Q(1, 3000)


def budgets() -> None:
    # 1.415 > sqrt(2). The large-degree branch has at most eleven large blocks.
    assert 1415**2 > 2 * 1000**2
    assert 12 * 23 > 256
    small = (1415 * 2**77 * sum(800**i for i in range(6)) + 999) // 1000
    large = 2**40 * sum(6000**i for i in range(6))
    group = 512 * 2 ** (65 + 29)
    assert small + large + group < 2**126 < B
    assert 2**114 + 2**66 * N * (N - 1) < B
    print(f"Five parameters give at most {small + large + group} labels")


def one_exception() -> None:
    m = N // 256
    delta = m // 16
    amplitudes = 90160309568773188634799233444410678
    assert 2 * 2**115 < amplitudes
    assert 2 * 3**63 < 2**115
    assert 1 + 1709 * amplitudes < B < 1 + 1710 * amplitudes
    assert 2**126 < 1 + 1709 * amplitudes
    assert Q(2 * N * 96, 7 * 62) < 114 * m - 2 * delta
    # Use bit lengths rather than forming a binomial with 478 million inputs.
    assert (N + 1).bit_length() + (114 * m + 1).bit_length() + 57 * m + 1 + (
        2 * delta * (2 * N + 1).bit_length()
    ) < 114 * m
    for g in (2452, 2453):
        a = 132 * m + g - 1
        assert m // g == (1710 if g == 2452 else 1709)
        assert 254 * m - a >= 57 * m and a + 57 * m <= 254 * m
        print(
            f"At {N - a} errors one exceptional mark gives {1 + (m // g) * amplitudes} labels"
        )


def rank(rows: list[list[int]], p: int) -> int:
    a = [row.copy() for row in rows]
    r = 0
    for col in range(len(a[0])):
        pivot = next((i for i in range(r, len(a)) if a[i][col] % p), None)
        if pivot is None:
            continue
        a[r], a[pivot] = a[pivot], a[r]
        inv = pow(a[r][col], -1, p)
        for i in range(r + 1, len(a)):
            scale = a[i][col] * inv % p
            a[i] = [(v - scale * w) % p for v, w in zip(a[i], a[r], strict=True)]
        r += 1
    return r


def exact_exception() -> None:
    m = N // 256
    p = 52435875175126190479447740508185965837690552500527637822603658699938581184513
    total = 90160309568773188634799233444410678
    lifted = (total * comb(122, 5) - 1) // comb(253, 5) + 1
    w = m // 61
    assert lifted == 2251317103464240935200480156018661
    assert 2 * w * lifted**2 + lifted < p // 2
    assert w * lifted > B and lifted > 2**110
    assert Q(2 * N, 7) + Q(34 * N, 110) < 153 * m
    assert 4**4 * 6**153 < 2**404 and 2 * 3**63 < 2**101
    b = m // 8 + 62
    assert (m - 61) // 5 - b > m // 16
    assert (m - b - 60) // 61 >= m // 122
    assert 3 * N < 2**13 * b
    assert 256 + (b + 1).bit_length() + 13 * b < 2 * m
    assert 132 * m - 2 * b > 128 * m
    assert p > 2**254
    assert min(254 * (m // 16), 253 * (m // 122)) > 2 * m + 4
    assert 16 * 2 * N < p
    assert 8 * 14 * m * comb(248, 128) < p * comb(131, 3)
    print(
        f"Exact exceptional witness gives {w * lifted + 1} labels at {N - 132 * m - 60} errors"
    )


def coordinates() -> None:
    """Test independent missing sites in different and coincident fibers."""
    p, d, k = 1009, 4, 3

    def numerator(x: int) -> int:
        return (x**4 + 2 * x**2 + 7) % p

    def denominator(x: int) -> int:
        return (x**2 + x + 3) % p

    def divided(x: int, a: int) -> int:
        if x == a:
            return (
                (4 * a**3 + 4 * a) * denominator(a) - (2 * a + 1) * numerator(a)
            ) % p
        return (
            (numerator(x) * denominator(a) - numerator(a) * denominator(x))
            * pow(x - a, -1, p)
        ) % p

    fibers: dict[int, list[int]] = {}
    for x in range(p):
        if denominator(x):
            y = numerator(x) * pow(denominator(x), -1, p) % p
            fibers.setdefault(y, []).append(x)
    full = [(y, f) for y, f in fibers.items() if len(f) == d]
    assert len(full) >= 6
    for selection in ((0, 0, 0, 0), (0, 0, 1, 2), (0, 1, 2, 3)):
        errors = [full[j][1][i] for i, j in enumerate(selection)]
        rows = []
        for y, fiber in full[:6]:
            block = [[divided(x, a) for a in errors] for x in fiber]
            assert rank(block, p) == d
            for j, a in enumerate(errors):
                if a in fiber:
                    assert all(
                        (row[j] != 0) == (x == a)
                        for x, row in zip(fiber, block, strict=True)
                    )
            rows.extend(
                [
                    denominator(x) ** (k - 1) * divided(x, a) * y**j % p
                    for a in errors
                    for j in range(k)
                ]
                for x in fiber
            )
        assert rank(rows, p) == k * d
        # Each column must be a polynomial of degree < kd.
        sites = [x for _, f in full[:6] for x in f]
        augmented = [
            row + [pow(x, j, p) for j in range(k * d)]
            for row, x in zip(rows, sites, strict=True)
        ]
        assert rank(augmented, p) == k * d
    assert 126 * 66576 <= 2**23 and 127 * 66576 <= 2**24
    print("Rational quotient coordinates passed three correction patterns over F_1009")


if __name__ == "__main__":
    shadow_bounds()
    local_entropy()
    entropy_bounds()
    separation()
    budgets()
    one_exception()
    exact_exception()
    coordinates()
