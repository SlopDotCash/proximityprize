"""Exact population tests for occupied-sites.md. Use assertions."""

import argparse

if __name__ == "__main__":
    argparse.ArgumentParser(description=__doc__, allow_abbrev=False).parse_args()

import json
from fractions import Fraction
from itertools import combinations
from math import isqrt, prod

N = 2**30
PROFILES = ((2, 723288418), (4, 474369421), (8, 310710570), (16, 204309249))
ORDER = 4
ALLOWANCE = 10


def discrete_gap(m, delta):
    """Use adjacent integral values of |2 * site count - m|."""
    second = N * m * m - 4 * m * delta * (m - 1)
    left = isqrt(second // N)
    left -= (left - m) % 2
    assert 0 <= left < m and N * left**2 <= second < N * (left + 2) ** 2
    total = Fraction(second + N * left * (left + 2), 2 * left + 2)
    return N // 2 - delta - total / (2 * m)


def cauchy_floor(m, delta):
    """Floor of n/2-delta-sqrt(n²/4-n*delta*(1-1/m))."""
    radicand = N * N * m // 4 - N * delta * (m - 1)
    root = isqrt(radicand // m)
    ceiling = root + (m * root**2 < radicand)
    assert m * (ceiling - 1) ** 2 < radicand <= m * ceiling**2
    return N // 2 - delta - ceiling


def pure_gap(m, delta, degree):
    assert m >= 3
    return Fraction(2 * (m * delta - (N - degree)), (m - 1) * (m - 2))


def profile(rate, agreements):
    degree = N // rate - 1
    delta = agreements - degree
    assert 0 < delta < N // 4 and agreements <= N
    charge = ORDER + ALLOWANCE
    excluded = next(m for m in range(2, 1025) if discrete_gap(m, delta) > charge)
    pure = next(m for m in range(3, 1025) if pure_gap(m, delta, degree) > charge)
    assert discrete_gap(2, delta) == 0 and delta > charge
    for m in range(2, excluded + 1):
        assert cauchy_floor(m, delta) <= discrete_gap(m, delta)
    gap = discrete_gap(1024, delta)
    threshold = (gap - charge) / (gap + delta)
    return {
        "rate_denominator": rate,
        "agreements": agreements,
        "delta": delta,
        "zero_defect_cap": excluded - 1,
        "pure_cap": pure - 1,
        "first_gap_floor": int(discrete_gap(excluded, delta)),
        "first_pure_gap_floor": int(pure_gap(pure, delta, degree)),
        "cauchy_floor_1024": cauchy_floor(1024, delta),
        "gap_floor_1024": int(gap),
        "defect_basis_points": int(10000 * threshold),
        "minimum_separant_degree": ORDER * (agreements - ALLOWANCE),
    }


def controls():
    # The local envelope is affine in p on each side of 1/2.
    for ell in range(1, 18):
        for defect in range(ell + 1):
            for h in range(100):
                c = max(0, h - ell, (h - defect + 1) // 2)
                for twice_p in range(3):
                    assert h * twice_p - 2 * c <= defect * twice_p + 2 * (
                        ell - defect
                    ) * max(0, twice_p - 1)
    for m in range(2, 65):
        for hits in range(m + 1):
            x = abs(2 * hits - m)
            for left in range(m % 2, m, 2):
                assert (2 * left + 2) * x <= x * x + left * (left + 2)
            if m >= 3:
                assert max(0, 3 * hits - 2 * m) * (m - 1) * (m - 2) <= m * (
                    hits - 1
                ) * (hits - 2)
            for r in range(1, 7):
                for j in range(min(m - 2, m * (r - 1) // (r + 1)) + 1):
                    assert max(0, (r + 1) * hits - r * m) * (m - j) * (
                        m - j - 1
                    ) <= m * (hits - j) * (hits - j - 1)
    for r in range(1, 17):
        for q in range(1, 20):
            last = -1
            for h in range(100):
                c = h - min(q, h // (r + 1))
                assert c >= last and c >= r * (h - c)
                last = c
                for a in range(17):
                    assert a * h - (16 * c) <= q * max(0, (r + 1) * a - 16 * r)


def check_chains():
    # For each of the nonempty descending chains through order six, choose
    # successive last degrees 1 or 3 and vary the terminal degree.
    for length in range(1, 7):
        for chain in combinations(range(1, 7), length):
            theta = prod(Fraction(r + 1, r) for r in chain)
            slope = 1 / (theta - 1)
            for q in (1, 3):
                for m in range(6):
                    ell = m + length * q
                    defect = theta * m
                    if defect > ell:
                        continue
                    adjusted = ell - min(1, slope) * (ell - defect)
                    for c in range(25):
                        h = c + m
                        for r in chain:
                            h += min(q, h // r)
                        assert h <= c + ell and h <= theta * (c + m)
                        assert h <= 2 * c + adjusted
                        if slope >= 2:
                            assert 2 * h <= 3 * c + 2 * defect


def verify():
    controls()
    check_chains()
    rows = [profile(*profile_data) for profile_data in PROFILES]
    assert [row["zero_defect_cap"] for row in rows] == [5, 5, 6, 7]
    assert [row["pure_cap"] for row in rows] == [2, 3, 5, 7]
    return rows


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled")
    for row in verify():
        print(json.dumps(row, sort_keys=True))
