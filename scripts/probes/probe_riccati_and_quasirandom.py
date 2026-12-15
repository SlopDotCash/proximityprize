#!/usr/bin/env python3
"""Recompute, in exact arithmetic, the numerical tables of RiccatiCrossRatioListCap and
ListQuasirandomConcentration (docs/research/proximity-gap/riccati-and-quasirandom-list-bounds.md).

This checks the integer and rational arithmetic only. It does not test the Lean theorems, and the
tables it checks are not list-size bounds for Reed-Solomon codes.
"""

import argparse

if __name__ == "__main__":
    argparse.ArgumentParser(description=__doc__, allow_abbrev=False).parse_args()

from fractions import Fraction
from math import comb


def check_riccati():
    n = 1 << 30
    d = (1 << 26) - 1
    expected = [
        (805306371, 268435453, 13),
        (815306371, 258435453, 15),
        (825306371, 248435453, 18),
        (850306371, 223435453, 39),
        (872415231, 201326593, 218103808),
    ]
    print("=== 1. Rate-1/16 Riccati Cross-Ratio Caps ===")
    for e, t, cap in expected:
        assert e + t == n
        assert t > 3 * d
        got = (n - 3 * d) // (t - 3 * d)
        assert got == cap, f"mismatch at e={e}: {got} vs {cap}"
        print(f"  [PASS] e={e:,}, t={t:,}: L <= {got:,}")


def check_quasirandom():
    n = 1 << 30
    cases = [
        ("1/8  J+1 B1", 134217727, 379625061, n + 1, (17558, 8779, 5223)),
        ("1/2  J+1 B2", 536870911, 759250124, 2 * n + 1, (46770, 45775, 39007)),
        ("1/4  J+1 B2", 268435455, 536870910, 2 * n + 1, (69512, 47768, 28964)),
        ("1/16 J+1 B2", 67108863, 268435453, 2 * n + 1, (50499, 15598, 5467)),
    ]
    print("\n=== 2. Exact r=1,2,3 Quasirandom RMS Certificates ===")
    for name, d, t, m, bounds in cases:
        for r, B in zip((1, 2, 3), bounds):
            cn, ct, cd = comb(n, r), comb(t, r), comb(d, r)
            lhs = m * (ct - cd) * cn + m * m * (cd * cn - ct * ct)
            rhs = B * B * cn * cn
            assert lhs <= rhs, f"FAILED {name} r={r}"
            assert (B - 1) * (B - 1) * cn * cn < lhs, f"bound not tight at {name} r={r}"
        print(f"  [PASS] {name}: tight integer RMS ceilings (r=1,2,3) = {bounds}")

    print("\n=== 3. Exact-t Agreement Fraction Certificates ===")
    frac_cases = [
        ("1/2 J+1 B2", 536870911, 759250124, 2 * n + 1, Fraction(6398, 10000)),
        ("1/8 J+1 B1", 134217727, 379625061, n + 1, Fraction(5939, 10000)),
        ("1/2 J+1 B1", 536870911, 759250124, n + 1, Fraction(5666, 10000)),
    ]
    for name, d, t, m, f_lb in frac_cases:
        rhs = m * m * (n * d - t * t) + m * n * (t - d)
        den = 2 * m * t - n
        exact_frac_min = 1 - Fraction(rhs, m * den)
        assert exact_frac_min >= f_lb, f"FAILED {name}: {float(exact_frac_min)} < {float(f_lb)}"
        print(f"  [PASS] {name}: exact-t fraction >= {float(exact_frac_min)*100:.4f}% >= {float(f_lb)*100:.2f}%")


if __name__ == "__main__":
    check_riccati()
    check_quasirandom()
    print("\nAll table arithmetic reproduced (arithmetic only).")
