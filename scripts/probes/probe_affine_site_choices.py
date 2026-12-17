#!/usr/bin/env python3
"""Exact rational tangents for local choices of over-budget RS witnesses."""

import argparse
from fractions import Fraction as Q
from itertools import product
from math import comb

N = 2**30
MIN_LIST = 154095187621958656428822154526901524486
# Error counts tested. No assertion that they are unsafe.
MCA = (344548886, 588103005, 751767825, 860030152)
LIST = (351392825, 599662225, 763069706, 869444372)


def check(test):
    if not test:
        raise ArithmeticError("failed site-choice check")


def allowance(order, k):
    """Upper bound on total collision probability, summed over sites."""
    if order == 2:
        return k - 1 + Q(N - k + 1, MIN_LIST)
    check(order == 3)
    return k - 1 + Q(N * (N + 1), MIN_LIST)


def tangent(order, t, u):
    """s is the uncovered-site contact. x is the t-choice contact."""
    check(0 < u <= 1 and t > 0)
    m = t - 1
    if t == 1:
        s, x, y = 1 - u, Q(1), Q(0)
    elif order == 2:
        s = 1 - u
        x, y = (1 + m * s) / t, (1 - s) / t
    else:
        den = 1 + u * u + 2 * m * u
        s, x, y = (1 - u * u) / den, (1 + u * u) / den, 2 * u / den
    d = order
    check(0 <= s < 1 and 0 <= y <= x <= 1 and x + m * y == 1)
    check(t == 1 or x ** (d - 1) - y ** (d - 1) == s ** (d - 1))
    slope = d * s ** (d - 1)
    base = (d - 1) * s**d
    fee = x**d + m * y**d - slope * x + base
    check(fee > 0 and (t == 1 or slope / t - base + fee <= Q(1, t ** (d - 1))))
    return slope, base, fee


def cap(d, k, errors, t, u):
    slope, base, fee = tangent(d, t, u)
    return (allowance(d, k) - slope * (N - errors) + base * N) / fee


def candidate(d, k, e, t):
    """Grid search only selects a dual witness. Optimality is unnecessary."""
    scale = 10**6

    def bound(i):
        return cap(d, k, e, t, Q(i, scale))

    lo, hi = 1, scale
    while hi - lo > 6:
        a, b = (2 * lo + hi) // 3, (lo + 2 * hi) // 3
        if bound(a) <= bound(b):
            hi = b
        else:
            lo = a
    result, i = min((bound(i), i) for i in [scale, *range(lo, hi + 1)])
    check(result >= 0)
    return i, N - min(N, result.__floor__())


def small_checks():
    # Exhaustive occupancies for small partitions. The first class may
    # contain incidental agreements when there is no central class.
    tested = 0
    for d, t in product((2, 3), range(1, 5)):
        for u in (Q(1), Q(3, 4), Q(1, 4)):
            slope, base, fee = tangent(d, t, u)
            for parts in product(range(6), repeat=t):
                size = sum(parts)
                if size == 0:
                    continue
                mass = sum(Q(b, size) ** d for b in parts)
                check(mass >= slope * Q(parts[0], size) - base + fee)
                # For scalar lists the center can be absent. For t lines
                # an absent center allows at most t isolated agreements.
                p = Q(0) if d == 2 else min(Q(1, t), Q(t, size))
                check(mass >= slope * p - base + fee)
                tested += 1
    return tested


def main():
    argparse.ArgumentParser(description=__doc__, allow_abbrev=False).parse_args()
    print("partition and tangent checks", small_checks())
    for j in range(4):
        k = N >> (j + 1)
        for d, e in ((3, MCA[j]), (2, LIST[j])):
            print(f"rate 1/{2 ** (j + 1)} d={d} A={N - e}")
            for t in (1, 2, 3, 4, 8, 16, 32):
                index, outside = candidate(d, k, e, t)
                if outside > 0:
                    print(f"  t={t:2} u={index:7}/1e6 outside>={outside:,}")
        for degree in range(4):
            for t in (1, 2, 3, 4, 8, 16):
                loss = N * (comb(degree + 1, 2) + max(degree, 1) * N)
                check(t ** (degree + 1) * loss < MIN_LIST)


if __name__ == "__main__":
    main()
