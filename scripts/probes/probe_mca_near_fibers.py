#!/usr/bin/env python3
"""Exact arithmetic for the 136-fiber dichotomy in mca-near-fibers.md."""

from fractions import Fraction as Q

from probe_mu64_unit_lattice import require

M = 2**22
DELTA = Q(7, 128)
MAX_LOSS = 4+DELTA


def rotations():
    cases = []
    # The difference (right - left) of the rotation inequality is
    # increasing in b throughout 0 <= b < 7s/128 for s >= 2.
    for i in range(1, 23):
        s = 2**i
        require(2*s-1 > 2*s*MAX_LOSS/136, "derivative sign")
        top = (7*s-1)//128
        for b in range(top, 0, -1):
            z = 4*s+b
            if z*z > 136*(2*(b-1)*(s-1)+z):
                break
            cases.append((s, b))
    require(cases == [(32, 1), (64, 3)], "rotation shapes")
    require(4*63 == 252 and 3*64 < 243 and 2+16+16 < 63, "cubic exclusion")
    print("Candidate shapes", cases, "before the cubic exclusion")


def auxiliary():
    for d in range(1, 9):
        n = (15*d)//2+1
        require(6*n+15*d < 8*n, "six derivative conditions")
        require(2*(n-1) < 31*((d+1)//2), "short derivative numerator")
        require(n-1+256 <= 316, "characteristic")
        require((n-1+256+3*129)//6 <= 117, "multiplicity bound")
    print("At most 117 matches for the quartic, need 129")


if __name__ == "__main__":
    rotations()
    auxiliary()
    require(132*M-DELTA*M == 553418752 and DELTA*M+2452 == 231828, "score")
