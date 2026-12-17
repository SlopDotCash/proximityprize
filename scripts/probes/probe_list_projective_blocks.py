#!/usr/bin/env python3
"""Rational bounds and the sharp dihedral alternative for compressed evaluations."""

from fractions import Fraction as Q
from math import comb, factorial, prod

B = 154095187621958656428822154526901524485


def check(test):
    if not test:
        raise ArithmeticError("projective block check failed")


def interpolation():
    # t = h/d <= 1. The j=0 factor is 112 and all others
    # increase with t. This covers every q <= 29.
    short = prod(Q(224+j, 2+j) for j in range(30))
    check(1000*short < 164*B)
    print("Degree through 29 at d >= h:", int(short))
    check(4*sum(Q(1, j*3**j) for j in (1, 3, 5, 7)) > Q(1386, 1000))

    def lower(r, m, k, large):
        t = Q(8*(k-r)+7, 8)
        arg = Q(1386, 1000)*t/m
        # For the tail, evaluate binom(m,j)/m^j at its smallest m.
        a = arg/3 if large else sum(arg**j/factorial(j) for j in range(1, 9))/3
        # Round down to a common denominator before taking powers.
        den = 10**10
        v = int(a*den)
        return Q(sum(comb(r, k-j)*comb(m, j)*v**j*den**(k-j)
                     for j in range(k-r, min(m, k)+1)), den**k)

    for k in (31, 32):
        # A lower bound for each message and an upper bound for the grid.
        least = min(lower(r, m, k, m == 256) for r in range(k+1)
                    for m in range(k+1-r, 257))
        total = sum(Q(comb(178, k-j)*comb(156, j), 3**j) for j in range(k+1))
        print("Interpolation size", k, "score at least", int(least*1000),
              "/ 1000, available / B below", int(1000*total/B)+1, "/ 1000")
        check(least > 25 and total < 15*B)


def main():
    interpolation()
    p = Q(1)
    for j in range(1, 30):
        a = Q(8192-236*(j-1), 257-j)
        check(a + (j-1)*(236-a)/256 == 32)
        check(0 <= a <= 32 and (256-a)/(34-a) > 1)
        p *= (256-a)/(34-a)
    check(p < B)
    print("Dimension at most 29:", int(p), "below", B)
    check(30+6*38 > 256 and 37+1-30 == 8)
    check(204*2 > 264-27)
    check(6*204-2*256 > (3*264+8-6*27)*Q(32, 29))
    print("Strict intersection margin in units of h above",
          int(6*204-2*256-(3*264+8-6*27)*Q(32, 29)))
    # Fix c a generator of mu_512. Its involution pairs j with 1-j.
    pairs = {tuple(sorted([i, (1-i) % 512])) for i in range(512)}
    check(len(pairs) == 256 and all(a != b for a, b in pairs))
    print("256 disjoint pairs under the involution")


if __name__ == "__main__":
    main()
