#!/usr/bin/env python3
"""Integer replay for cross-ratio descent, contact counts and physical splits."""

from fractions import Fraction as Q
from math import comb

D = 32*2**22-1
PRIZE = 154095187621958656428822154526901524485


def check(p):
    if not p:
        raise ArithmeticError("projective descent certificate failed")


def three(r):
    # The charge 1+2k-3q is distributed over all q-subsets.
    totals = [Q(0), Q(0)]
    for q in range(r+1):
        cost = max([Q(0)]+[Q(1+2*k-3*q, comb(k, q)) for k in range(q, r+1)])
        totals[q % 2] += 127*comb(r, q)*cost
    return 1+4*r+max(totals)


def log2_inverse_le(fraction, value):
    return (fraction.numerator**value.denominator << value.numerator
            >= fraction.denominator**value.denominator)


def split():
    # For p in [a,b] and pole weight x, retaining p works if x <= u.
    # Otherwise the opposite side pays for its logarithmic cost.
    values = [128, 96, 64, 32, 16, 8, 4, 2]
    factor = Q(13, 100)
    for l, r, mark in zip(values, values[1:], [46, 70, 90, 150, 200, 250, 400]):
        u = Q(mark, 1000)
        check(log2_inverse_le(Q(1, l), (1-u)**2/factor))
        check(log2_inverse_le(1-Q(1, r), u**2/factor))
    check((1-Q(1, 128))*Q(2*2**22+1, 256*2**22) > Q(127, 128**2))
    check(Q(D, 10630000)+Q(6*D, 3200*2**20) < 99*factor)
    check(3200**2 < 10630000 <= 3261**2)


def all_rates():
    n = 2**30
    for rate, t, limit, d2, d3, a, prod, root in [
        (2, 549453858, 249, 8521761, 6468325, 6458, 43316000, 6581),
        (4, 278921216, 249, 4260881, 3234163, 4566, 21418000, 4627),
        (8, 142606336, 249, 2130441, 1617082, 3200, 10630000, 3260),
        (16, 71303168, 247, 1065221, 815088, 2440, 6039000, 2457),
    ]:
        degree = n//rate-1
        b = n//(t-degree)
        check(2*degree < 126*d2)
        check(3*degree <= limit*d3)
        check((three(limit)-1-4*limit)*b/127+1+4*limit < PRIZE)
        scale = 256 if rate == 16 else 128
        cost = Q(115, 1000)*98 if rate == 16 else Q(13, 100)*99
        check(Q(t-degree, n) > Q(1, scale))
        check(a*a <= prod <= (root+1)**2)
        check(Q(degree, prod)+Q(6*degree, a*2**20) < cost)
        print("Rate 1/", rate, "level-zero population", b, "index cap", root)
    check(log2_inverse_le(Q(1, 256), Q(96, 100)**2/Q(115, 1000)))
    check(log2_inverse_le(Q(127, 128), Q(4, 100)**2/Q(115, 1000)))


def local_generation():
    h = 2**22
    n = 256*h
    check((1-Q(1, h))*(2*h+1)/64-Q(n, 16384)-Q(n, h) > 65279)
    check(279*2**125 > h*n)
    check((1-Q(1, 2**126))*(2*h+1)-Q(n*h, 2**126) > 2*h)
    check(2*D < 128*2130441)


def main():
    check((256*2**22)//(2*2**22+1) == 127)
    check(2*D <= 120*2236963)
    check(127*2**119+127*121+241 < 2**126 < PRIZE)
    check(2*D < 126*2130441)
    for r, bits in [(247, 126), (111, 62)]:
        ans = three(r)
        check(ans < 2**bits)
        print("At", r, "tests the three-conjugate bound is at most", int(ans))
    check(3*D <= 247*1630175)
    check(three(249) < PRIZE and 3*D <= 249*1617082)
    split()
    all_rates()
    local_generation()
    print("Degree and conjugacy product below 10,630,000")


if __name__ == "__main__":
    main()
