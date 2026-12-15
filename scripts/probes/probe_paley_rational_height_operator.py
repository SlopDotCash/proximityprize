#!/usr/bin/env python3
"""Exact finite checks for the rational-height Paley operator argument.

The tests use integer matrices and autocorrelations on finite unit groups.
The analytic character estimate and the smooth Mellin majorant are external
to these checks.
"""

import argparse

if __name__ == "__main__":
    argparse.ArgumentParser(description=__doc__, allow_abbrev=False).parse_args()

from collections import Counter
from functools import lru_cache
from itertools import product
from math import gcd, isqrt


def require(condition: bool, detail: object) -> None:
    if not condition:
        raise ArithmeticError(detail)


@lru_cache(None)
def character(p: int, value: int) -> int:
    power = pow(value, (p - 1) // 2, p)
    return -1 if power == p - 1 else power


def points(p: int, width: int, height: int) -> list[tuple[int, int]]:
    """One primitive lift per projective site, using p as the infinity label."""
    lifts = {}
    for a in range(-width, width + 1):
        for b in range(height + 1):
            if gcd(a, b) == 1:
                site = a * pow(b, -1, p) % p if b % p else p
                lifts.setdefault(site, (a, b))
    return list(lifts.values())


@lru_cache(None)
def units(modulus: int) -> tuple[int, ...]:
    return tuple(x for x in range(modulus) if gcd(x, modulus) == 1)


def multiplier(x: tuple[int, int], y: tuple[int, int]) -> tuple[int, int]:
    a, b = x
    e, f = y
    modulus = abs(a * f - b * e)
    possible = [k for k in units(modulus)
                if (k * a - e) % modulus == 0 and (k * b - f) % modulus == 0]
    require(len(possible) == 1, (x, y, possible))
    return modulus, possible[0]


def correlation(values: Counter, modulus: int, h: int) -> int:
    return sum(values[x] * values[h * x % modulus] for x in units(modulus))


def test_multiplier_squares(p: int, modulus: int, limit: int) -> int:
    """Check the gcd splitting and Parseval identity by integer reindexing."""
    left = [0] + [character(p, i) * (2 + i % 3) for i in range(1, limit + 1)]
    right = [0] + [character(p, i) * (3 - i % 5) for i in range(1, limit + 1)]
    direct = {}
    strata = Counter()
    for k in units(modulus):
        direct[k] = sum(left[m] * right[n] for m in range(1, limit + 1)
                        for n in range(k * m % modulus, limit + 1, modulus))
    tests = 0
    for g in range(1, min(modulus, limit) + 1):
        if modulus % g:
            continue
        s = modulus // g
        a, b = Counter(), Counter()
        for j in range(1, limit // g + 1):
            if gcd(j, s) == 1:
                a[j % s] += left[g * j]
                b[j % s] += right[g * j]
        separated = {k: sum(a[j] * b[k * j % s] for j in units(s))
                     for k in units(modulus)}
        strata.update(separated)
        # Expanding the Fourier-side squared product and using orthogonality
        # gives the product of the two autocorrelations below.
        moment = sum(correlation(a, s, h) * correlation(b, s, h) for h in units(s))
        copies, remainder = divmod(len(units(modulus)), len(units(s)))
        require(remainder == 0 and copies <= g, (modulus, s, g))
        require(sum(value * value for value in separated.values()) == copies * moment,
                (p, modulus, g, moment))
        tests += 1
    require(all(strata[k] == direct[k] for k in units(modulus)), (p, modulus, limit))
    return tests


def test_gram(p: int, width: int, height: int, column: int,
              shear: int, scale: int) -> tuple[int, int, int]:
    """Use the relative projectivity (c,d) ↦ (scale*c + shear*d, scale*d)."""
    rows = points(p, width, height)
    cols = points(p, column, column)
    if width == height == isqrt(p) + 1:
        require(len(rows) == p + 1, (p, len(rows)))
    box = list(product(range(-column, column + 1), repeat=2))
    limit = (scale * width + (scale + abs(shear)) * height) * column
    require(gcd(scale, p) == 1, (scale, p))
    imprimitive = 0
    multiplicities = Counter()
    trace, larger_trace = 0, 0
    for i, (a, b) in enumerate(rows):
        a1, b1 = a * scale - b * shear, b * scale
        for j in range(i, len(rows)):
            e, f = rows[j]
            e1, f1 = e * scale - f * shear, f * scale
            exact = sum(character(p, a1 * d - b1 * c)
                        * character(p, e1 * d - f1 * c) for c, d in cols)
            enlarged = sum(character(p, a1 * d - b1 * c)
                           * character(p, e1 * d - f1 * c) for c, d in box)
            factor = 1 if i == j else 2
            trace += factor * exact**2
            larger_trace += factor * enlarged**2
            if i == j:
                continue
            modulus, k = multiplier((a, b), (e, f))
            require(modulus % p != 0, (p, i, j))
            multiplicities[modulus, k] += 1
            multiplicities[modulus, pow(k, -1, modulus)] += 1
            h1, h2 = gcd(a1, b1), gcd(e1, f1)
            if h1 > 1 or h2 > 1:
                imprimitive += 1
            require(scale**2 % h1 == scale**2 % h2 == 0, (h1, h2, scale))
            row1, row2 = (a1 // h1, b1 // h1), (e1 // h2, f1 // h2)
            reduced, slope = multiplier(row1, row2)
            require(reduced * h1 * h2 == modulus * scale**2, (modulus, reduced))
            lifts = [z for z in units(modulus) if (h1 * z - h2 * slope) % modulus == 0]
            require(k in lifts and len(lifts) <= h1, (k, lifts, h1))
            # Reconstruct all integer points from their two reduced determinants.
            count, reconstructed = 0, 0
            determinant = (a * f - b * e) * scale**2
            xlim, ylim = limit // h1, limit // h2
            for m in range(-xlim, xlim + 1):
                first = -ylim + (slope * m + ylim) % reduced
                for n in range(first, ylim + 1, reduced):
                    raw_c = e1 * h1 * m - a1 * h2 * n
                    raw_d = f1 * h1 * m - b1 * h2 * n
                    require(raw_c % determinant == raw_d % determinant == 0, (m, n, k))
                    d = raw_d // determinant
                    c = raw_c // determinant
                    if abs(c) <= column and abs(d) <= column:
                        count += 1
                        reconstructed += character(p, h1 * m) * character(p, h2 * n)
            require((count, reconstructed) == (len(box), enlarged), (p, i, j, k))
    require(trace <= larger_trace, (p, trace, larger_trace))
    # An explicit loose constant for these multiplier counts. The proof uses
    # a geometric bound on directions and the possible second basis vectors.
    for (modulus, k), size in multiplicities.items():
        require(size * modulus <= 128 * max(width, height)**2, (p, modulus, k, size))
    return sum(multiplicities.values()), len(multiplicities), imprimitive


def main() -> None:
    pairs, classes, strata, imprimitive = 0, 0, 0, 0
    for p in (3, 5, 7, 11, 13, 17, 23):
        edge = isqrt(p) + 1
        for width, height, column, shear, scale in (
            (edge, edge, edge, 0, 1), (edge, 1, 2, -1, 1),
            (2, edge, min(3, edge), 2, 1), (edge, edge, 2, 1, 2),
        ):
            pair_count, class_count, nonprimitive = test_gram(p, width, height, column, shear, scale)
            imprimitive += nonprimitive
            pairs += pair_count
            classes += class_count
        for modulus in range(1, 2 * edge**2 + 1):
            if modulus % p:
                strata += test_multiplier_squares(p, modulus, 2 * edge**2)
    require(imprimitive > 0, "missing content fixtures")
    print(f"{pairs} ordered pairs, {classes} multiplier classes, "
          f"{strata} gcd-stratum Parseval checks, {imprimitive} nonprimitive pairs, "
          "28 fourth-trace checks")


if __name__ == "__main__":
    main()
