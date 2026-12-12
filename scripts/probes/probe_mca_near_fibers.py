#!/usr/bin/env python3
"""Exact arithmetic for the 134- and 136-fiber arguments."""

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


def cubic_graph():
    for d in range(1, 7):
        h = (d+1)//2
        n = (31*h+1)//2
        require(2*(n-1) < 31*h, "two-block nonvanishing")
        dim = 12*n-8*n-28*d
        require(dim > 0, "nonempty auxiliary space")
        require((256+5*97+n-dim)//8 <= 96, "dimension after common factor")
    print("At most 96 matches for the cubic graph, need 97")


def trace_test():
    p = 52435875175126190479447740508185965837690552500527637822603658699938581184513
    z = pow(7, (p-1)//16384, p)
    require(pow(z, 8192, p) == p-1, "root order")
    a = [2, (z+pow(z, -1, p)) % p]
    for _ in range(2, 8193):
        a.append((a[1]*a[-1]-a[-2]) % p)
    traces = {(x+2) % p for x in a}
    require(len(traces) == 8193, "inversion classes")
    for i, j in [(1, 2), (3, 4)]:
        di, dj = (a[256*i]+2) % p, (a[256*j]+2) % p
        ratio = dj*pow(di, -1, p) % p
        require({t for t in traces if ratio*t % p in traces} == {0, di},
                "incompatible ratios")
    require(1+2*(31-2) < 194-134, "quadratic cap")
    print("At most 59 double fibers, need 60")


def shapes134():
    # For a fixed sheet count s, increasing b by one increases
    # the minimal pair count by exactly 2*floor((3*s+b)/134).
    cases = []
    for i in range(1, 23):
        s = 2**i
        top = (35*s-1)//1024
        require((3*s+top)//134 < s-1, "monotonicity")
        for b in range(top, 0, -1):
            t = 3*s+b
            u = t//134
            if u*(2*t-134*(u+1)) > 2*(b-1)*(s-1):
                break
            cases.append((s, b))
    require(cases == [(32, 1), (64, 2), (128, 4)], "134 rotation shapes")
    require(6*127-4*388+6*134 == 14, "quartic pairs")
    require(2*(14+7) == 42 and 6*128+42-2*388 == 34, "quartic contact")
    require(3+42+42 < 127 and 4*128 < 2*388-42, "quartic exclusion")
    require(35*M//1024 == 143360 and M+143360+2452 == 4340116, "134 score")
    print("134 fibers, candidate shapes", cases)



if __name__ == "__main__":
    shapes134()
    cubic_graph()
    trace_test()
    rotations()
    auxiliary()
    require(132*M-DELTA*M == 553418752 and DELTA*M+2452 == 231828, "score")
