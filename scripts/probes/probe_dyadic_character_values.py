#!/usr/bin/env python3
"""Check lengths, conductor divisors and exponents in the large-value application.

The cited character estimate is an external input. These are exact arithmetic
tests for the reduction to it. Python optimization does not disable them.
"""

import argparse
from fractions import Fraction as F
from math import gcd


def require(ok, *args):
    if not ok:
        raise ArithmeticError(args)


def cubert(n):
    a, b = 0, n
    while a + 1 < b:
        c = (a + b) // 2
        if c**3 < n:
            a = c
        else:
            b = c
    return b


def shifted(n, q):
    floor = cubert(q * q)
    if n == 0:
        # Singleton at 1. Move it to an odd integer in (floor,2*floor].
        return floor, floor + 1 + floor % 2
    b = (floor + n - 1) // n
    b += 1 - b % 2
    return b * n, b


def intervals():
    trials = 0
    for e in range(2, 65):
        q = 1 << e
        threshold = cubert(q * q)
        require((threshold - 1) ** 3 < q * q <= threshold**3)
        for n in [0] + [1 << j for j in range(2 * e)]:
            N, b = shifted(n, q)
            left, right = (1, 1) if n == 0 else (n + 1, 2 * n)
            require(N**3 >= q * q and N < b * left <= b * right <= 2 * N)
            require(gcd(b, q) == 1)
            require(N == n or N**3 <= 27 * q * q)
            if e <= 9:
                inv = pow(b, -1, q)
                for t in range(left, right + 1):
                    require((b * t * inv - t) % q == 0)
            trials += 1
    return trials


def divisors():
    count = 0
    for level in range(8, 129):
        q = 1 << level
        for exponent in (7 * level // 20, 2 * level // 5, 5 * level // 12):
            for bump in (0, 2, 6):
                H = (1 << (level - exponent)) + bump
                K = F(q, H)
                if not (K**3 > q and K**12 <= q**5):
                    continue
                a = K**12
                q1 = 1 << (((a.numerator // a.denominator).bit_length() - 1) // 5)
                require(q % q1 == 0 and q1**5 <= a < (2 * q1) ** 5)
                for j in (0, 1, 8, 15):
                    N = 3 * (2**j * K) ** 2
                    price = 2 ** (6 * j)
                    # N^3 / sqrt(q1), N^2 q1^(1/3), N^(12/5).
                    require((N**6 / q1) ** 5 <= 2**5 * 3**30 * price**10 * K**48)
                    require((N**6 * q1) ** 5 <= 3**30 * price**15 * K**72)
                    require(N**12 <= 3**12 * price**5 * K**24)
                count += 1
    return count


def exponents():
    count = 0
    for gap in (F(1, 100), F(1, 1000), F(1, 10**7)):
        beta = F(5, 23) - gap
        a = F(13, 5) + 1 - F(23, 5) * beta
        require(a > F(13, 5) and (a + 2) * beta < 1)
        boundary = 3 * (a - 1) / 2
        for j in range(41):
            b = boundary * j / 40
            require(max(2 + b - 3 * (a - 1), 2 + 3 * b - 6 * (a - 1)) < 0)
            b = boundary + (a - boundary) * j / 40
            k = b - a + 1
            require(2 * k >= 2 * b / 3 and 12 * k / 5 <= b)
            require(F(1, 2) + 2 * k - b <= F(5, 2) - a < 0)
            require(F(3, 4) + F(6, 5) * k - 3 * b / 4 <= F(39, 20) - 3 * a / 4 < 0)
            count += 1
    return count


def main():
    argparse.ArgumentParser(description=__doc__, allow_abbrev=False).parse_args()
    print("positioned blocks", intervals())
    print("conductor and divisor tests", divisors())
    print("scale exponents", exponents())


if __name__ == "__main__":
    main()
