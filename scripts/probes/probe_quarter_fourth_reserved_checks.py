#!/usr/bin/env python3
"""Independent accounting and endpoint checks for quarter-fourth-reserved.md."""

from fractions import Fraction as F
from math import ceil

import probe_quarter_fourth_reserved as main
import probe_quarter_mca_reserved_checks as other

assert __debug__, "Run without -O"


def endpoints():
    fourth = main.fourth
    for profile in fourth.PROFILES:
        m, slope, V, W, L, U, K, M, X, mu = profile
        for h in (main.LO, main.HI):
            caps = (W, L, V, fourth.H, U, K, M, X)
            shifted = (
                W - 4,
                L - 1,
                V - 11,
                fourth.H - h,
                U - 2,
                K - 1,
                M - 3,
                X - mu if mu else None,
            )
            N, J = fourth.sizes(*caps, key=103)
            P, Q = fourth.sizes(*shifted, key=103)
            assert (N, J) == fourth.sizes(*caps)
            assert (P, Q) == fourth.sizes(*shifted)
            for g in (6, 7):
                order = m + (6 - g) * slope
                local = (*caps[:2], None, *caps[3:])
                shifted_local = (*shifted[:2], None, *shifted[3:])
                cost = fourth.rank(order, *local, key=103)
                cost -= fourth.rank(order - g, *shifted_local, key=103)
                den = (m + 5 * slope) * (N - P)
                num = (N - P) * (m * main.A + slope * (5 * main.A - 10 * main.reserved.D))
                num += P * 11 * main.reserved.D - main.reserved.D * (J - Q) - main.reserved.n * cost
                if mu:
                    assert num > 0
                if profile == fourth.THREE and (h, g) == (171, 7):
                    assert 0 < num < den
                    assert F(num, den) == F(
                        368108181167295780275518964609054473, 390958702686453596076546758099962560
                    )
                    print("exact limiting numerator denominator", num, den, flush=True)
                    print("same sufficient test fails at A-1", num - den, flush=True)
    print("all 16 critical endpoint moments/ranks independently specialized", flush=True)


def main_check():
    main.configure()
    other.accounting()
    other.cleared_degree()
    endpoints()
    print("independent combined certificate checks passed", flush=True)


if __name__ == "__main__":
    main_check()
