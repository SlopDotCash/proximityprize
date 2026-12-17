#!/usr/bin/env python3
"""Exact joint bucket discrepancy bound at the marked-child anchor."""

import argparse

if __name__ == "__main__":
    argparse.ArgumentParser(description=__doc__, allow_abbrev=False).parse_args()

from functools import cache

TOP_MASS = 86764036582772168793392553041030091522908
SCALE = 128**2
DENOMINATOR = SCALE**127


def envelope(k, t):
    """Integer numerator over SCALE^127 for the absolute Fourier mass."""
    @cache
    def subtree(j, h):
        if h < 0:
            return 0
        if j == 32:
            # Inverse missing. Empty and one positive orientation only.
            weights = (SCALE, SCALE)
        else:
            a = (k * (128 - j) + 128 * t) % 256
            r = min(a, 256 - a)
            weights = (SCALE, 2 * (SCALE - r * r), SCALE)
        if j % 2:
            return weights[h] if h < len(weights) else 0
        return sum(w * subtree(j // 2, h - x) * subtree(128 - j // 2, h - x)
                   for x, w in enumerate(weights))
    return subtree(64, 7)


def main():
    numerator = sum(envelope(k, t) for k in range(256) for t in range(2) if k or t)
    error = (numerator + DENOMINATOR - 1) // DENOMINATOR
    deficit = 256 * (2**128 - 1) - TOP_MASS
    if error >= deficit:
        raise ArithmeticError("The error estimate does not suffice.")
    bound = (TOP_MASS + error) // 256
    print("Ceiling of absolute discrepancy numerator in the 256-bucket scale:", error)
    print("Deficit even before evaluation collisions:", deficit)
    print("Masks available in any bucket with 524288 pattern/sign slots at most:", bound)
    print("Top budget:", 2**128 - 1)


if __name__ == "__main__":
    main()
