#!/usr/bin/env python3
"""Exact arithmetic for recovery of affine rows from fractional linear ones."""

from fractions import Fraction as Q
from math import comb, prod


B = 154095187621958656428822154526901524485


def check(condition):
    if not condition:
        raise ArithmeticError("fractional linear class comparison failed")


def main():
    check(10000*comb(246, 33) > 11116*2**136)
    check(7*(2**30)**2 + 4*2**27 + 3*(comb(246, 33)+3)//2**254+1 < 2**254)
    m = Q(19, 20)
    target = 30*m
    err = Q(1, 200)
    check(2**22*err//1 == 20971)
    check(256-Q(1, 10)-32-2*(32-target)-28*err >= 216)
    check(256-Q(1, 10)-32-64*err >= 223)
    check(2*(32-target+7*err) == Q(707, 100) < 8)
    check(6*(46-1)+1 > 269)
    check(256//m == 269 and (256-target)//m == 239)
    check(256-Q(1, 10)-32-2*(32-target) >= 216)
    for excess, tests in [(Q(1, 2), 7), (m, 6)]:
        masses = [j*m+excess for j in range(30)]
        retained = B*prod((Q(339, 10)-x)/(256-x) for x in masses)
        cap = 127*(2**(tests-1)+1+tests)+1+2*tests
        print("Excess", excess, "retained above", int(retained), "pole cap", cap)
        check(retained > cap)
        robust = B*prod((Q(339, 10)-err-x)/(256-x) for x in masses)
        print("With errors above", int(robust), "charged above", int(robust*Q(99,100)))
        check(robust*Q(99, 100) > cap and robust > (12167 if tests == 7 else 5289))
        check((robust-2)*4 > robust*(Q(7, 2)+2*err))
    for s, t in [(0, 0), (0, 1), (Q(1, 8), Q(1, 8)), (Q(1, 8), 1),
                 (Q(1, 4), Q(1, 4)), (Q(1, 4), Q(3, 4)), (Q(1, 2), Q(1, 2))]:
        upper = 2*(Q(707,100)-t)**2+216*s+Q(512, 7)*(t-s)+34*(t-s)**2
        check(upper < Q(216**2, 239))
    zeros = [Q(32*269-223*i, 269-i) for i in range(28)]
    cap = prod((256-a)/(34-a) for a in zeros)
    print("Dimension 28 population at most", int(cap))
    check(cap < B)
    check(29+5*49 > 269 and 2*(48+2-29) <= 48+1)
    check(269+48+1-29 == 289)
    check(Q(223**2, 289) > Q(223, 4)+(Q(512, 7)+34)*Q(32, 37))


if __name__ == "__main__":
    main()
