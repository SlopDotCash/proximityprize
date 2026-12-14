#!/usr/bin/env python3
"""Verify exact integer witnesses and polynomial inequalities for CarbonListWeightedCubicDeficit."""

import argparse

if __name__ == "__main__":
    argparse.ArgumentParser(description=__doc__, allow_abbrev=False).parse_args()
from fractions import Fraction
from math import isqrt


def check(cond: bool, msg: str) -> None:
    if not cond:
        raise RuntimeError(f"Assertion failed: {msg}")


def verify_weighted_case(n: int, k: int, e: int, l_floor: int, r_witness: int) -> None:
    m = 2 * n + 1
    s = k - 1
    t = n - e
    check(s < t and t * t <= n * s, "invalid Johnson regime")
    check(s + s < t + l_floor, "cap must be strictly < 1")
    a = Fraction(t - s)
    eps = Fraction(n * s - t * t, n * (t - s))
    L = 1 + m * eps
    C = (L - 1) * (L + 1) ** 2
    rad = C * (m - 1 + L)
    check(rad <= r_witness * r_witness, f"R^2 check failed for e={e}")
    check((r_witness - 1) ** 2 < rad, f"R witness not minimal ceil-sqrt for e={e}")
    cap = Fraction(s - l_floor, t - s)
    lhs = (
        (1 - cap**2) * (2 * L * (L - 1) * (L + 1) ** 2)
        + cap * (L * (L**2 - 1) + C + r_witness)
        + cap**2 * (r_witness + L**2 - 1)
    )
    rhs = (1 - cap**2) * m
    check(lhs < rhs, f"strict weighted inequality failed at e={e}")


def verify_quarter_low_overlap() -> None:
    n = 1073741824
    m = 2147483649
    s = 268435455
    t = 536870910
    for l_val, expect_contradiction in [(901, True), (900, False)]:
        a = Fraction(t - s)
        L = 1 + m * Fraction(n * s - t * t, n * (t - s))
        cap = Fraction(s - l_val, a)
        upper = 2 * L * (L - 1) * (L + 1) ** 2
        lower = m * (1 - cap**2)
        check((upper < lower) == expect_contradiction, f"quarter l={l_val}")


def main() -> None:
    n = 1073741824
    verify_weighted_case(n, 134217728, 694116790, 0, 101729901)
    verify_weighted_case(n, 134217728, 694116791, 0, 107370869)
    verify_weighted_case(n, 67108864, 805306403, 0, 109431248)
    verify_quarter_low_overlap()
    print("probe_carbon_list_weighted_cubic: ALL CHECKS PASSED")


if __name__ == "__main__":
    main()
