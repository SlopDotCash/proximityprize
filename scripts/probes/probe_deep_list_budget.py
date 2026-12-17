#!/usr/bin/env python3
"""Compare BEEP and two-batch sampling for one scalar fold at the BLS prime.

Uses the pinned list caps. See docs/research/proximity-gap/deep-list-budget.md
for the event, the derivation and the distinction from ordinary MCA.
"""

import argparse
from fractions import Fraction

from replay_pinned_list_floors import N, P_BLS, ROWS

TARGET = Fraction(1, 2**128)


def beep_bound(q, cap, errors, x, samples, threshold):
    """Theorem 3.4 plus the chance of a bad challenge on a good seed."""
    if not errors + 2 <= threshold <= q:
        raise ValueError("BEEP requires e + 2 <= t <= q for this calculation")
    denominator = threshold * (threshold - 1) * (threshold - errors - 1)
    tail = (q * cap) ** 3 * x**samples / denominator
    return Fraction(threshold - 1, q) + tail


def split_fits(limit, base, cap, x):
    """Check base + (1 + cap * sqrt(x)) * x^(2/3) <= limit exactly."""
    if limit <= base:
        return False
    # Cube both sides after subtracting base. Separate the square root
    # and check the sign before squaring, to avoid false positives.
    y = cap**2 * x
    remainder = (limit - base) ** 3 / x**2 - 1 - 3 * y
    return remainder >= 0 and remainder**2 >= y * (3 + y) ** 2


def precision(base, cap, x):
    """Whole bits certified by the single batch of three and the 1+2 split."""
    single = base + cap * x
    # floor(log2(1 / single)) by integer division.
    single_bits = (single.denominator // single.numerator).bit_length() - 1
    low, high = 0, base.denominator.bit_length()
    assert split_fits(Fraction(1), base, cap, x)
    while high > low + 1:
        mid = (low + high) // 2
        if split_fits(Fraction(1, 2**mid), base, cap, x):
            low = mid
        else:
            high = mid
    assert split_fits(Fraction(1, 2**low), base, cap, x)
    assert not split_fits(Fraction(1, 2**high), base, cap, x)
    return single_bits, low


def check(row):
    q = P_BLS
    k, cap = row["k"], row["budget"]
    e = N - row["A"]
    assert N == 2**30 and N < q and k * row["den"] == N
    assert e + 1 == row["floor"] and 0 < e < N - k + 1
    assert 0 < cap <= q // 2**128
    mu = k.bit_length() - 1
    assert k == 2**mu
    base = Fraction(e + 1, q)
    univariate = Fraction(k - 1, q)
    multilinear = Fraction(mu, q)

    # At each fixed threshold, check both sides of the sample-count cutoff.
    for t, m in ((e + 2, 6), (q // 2**129, 4)):
        assert beep_bound(q, cap, e, univariate, m, t) <= TARGET
        assert beep_bound(q, cap, e, univariate, m - 1, t) > TARGET

    uni = precision(base, cap, univariate)
    mle = precision(base, cap, multilinear)
    assert uni[0] < 128 and uni[1] >= 136
    assert mle[0] < 128 and mle[1] >= 164
    print(f"1/{row['den']} | {e:,} | {uni[0]} | {uni[1]} | {mle[0]} | {mle[1]}")


if __name__ == "__main__":
    argparse.ArgumentParser(description=__doc__).parse_args()
    if not __debug__:
        raise RuntimeError("Run with assertions enabled")
    assert [row["den"] for row in ROWS] == [2, 4, 8, 16]
    print("rate | errors | univariate 3 | 1+2 | multilinear 3 | 1+2")
    for profile in ROWS:
        check(profile)
    print("BEEP univariate samples at fixed t: 6 for e+2, 4 for floor(q / 2^129)")
