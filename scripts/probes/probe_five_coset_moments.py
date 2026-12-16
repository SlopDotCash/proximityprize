#!/usr/bin/env python3
"""Verify the rational data certifying a real spectrum with five prescribed moments."""

from fractions import Fraction
import sys


def baseline(n):
    shift = Fraction(1, 2700)
    weights = (522, -1755, 2540, -1980, 810, -137)
    for center, multiplier in ((0, 6), (Fraction(n, 2), 32), (n, 7)):
        for offset, weight in enumerate(weights, start=1):
            coefficient = -multiplier * weight
            value = center - offset * shift
            yield abs(coefficient), value if coefficient > 0 else -value


def verify(n, p):
    if n < 1 or p < 2 or (p - 1) % n:
        raise ValueError("need n >= 1 and p = 1 mod n")
    k = (p - 1) // n
    atoms = tuple(baseline(n))
    sums = [sum(count * value**r for count, value in atoms) for r in range(6)]
    if sums[0] != 348480 or [sums[r] for r in (1, 3, 5)] != [-1, -n**2, -n**4]:
        raise ArithmeticError("baseline moment identities failed")
    maximum = max(abs(value) for _, value in atoms)
    if maximum != n - Fraction(1, 2700):
        raise ArithmeticError("incorrect baseline maximum")
    pairs = (k - int(sums[0])) // 2
    selected = k // 16
    if not 0 < selected < pairs:
        raise ValueError("too few cosets to interpolate the prescribed moments")
    second = (p - n - sums[2]) / 2
    fourth = (3*p*(n-1) - n**3 - sums[4]) / 2
    if not 0 < second <= selected * maximum**2:
        raise ValueError("second moment outside interpolation range")
    low = second**2 / pairs
    high = second**2 / selected
    t_squared = (fourth - low) / (high - low)
    if not 0 <= t_squared <= 1:
        raise ValueError("fourth moment outside interpolation range")
    if k - sums[0] - 2*pairs not in (0, 1):
        raise ArithmeticError("coset count mismatch")
    print(f"n={n} p={p} entries={k} max={maximum} baseline={sums[0]}")


if __name__ == "__main__":
    if len(sys.argv) == 3:
        if not all(value.isascii() and value.isdigit() for value in sys.argv[1:]):
            raise SystemExit("usage: probe_five_coset_moments.py [n p]")
        try:
            n, p = (int(value, 0) for value in sys.argv[1:])
        except ValueError:
            raise SystemExit("usage: probe_five_coset_moments.py [n p]")
        try:
            verify(n, p)
        except (ArithmeticError, ValueError) as error:
            raise SystemExit(str(error))
    elif len(sys.argv) != 1:
        raise SystemExit("usage: probe_five_coset_moments.py [n p]")
    else:
        n = 1 << 30
        # The endpoints cover the sparse band with integral coset counts.
        for p in (2**158 + 1, 2**159 - n + 1):
            verify(n, p)
