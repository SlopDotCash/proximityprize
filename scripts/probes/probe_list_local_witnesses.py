#!/usr/bin/env python3
"""Integer checks for the exact-pattern sampling obstruction."""

from fractions import Fraction as F


def main():
    n = 2**30
    h = 2**22
    k, t = 32*h, 34*h
    p = F(t, n)
    q = 1-p
    # Costs in bits, including Bernoulli conditioning and choosing the indices.
    overhead = 128+31
    single = p*q**19
    gap = single-F(1, 128)
    test1 = n*gap**2/(2*single)
    multi = 2-2*q**21-21*p*q**20
    diff = multi-(2*F(78, 100)+F(21, 128))
    test2 = n*diff**2/2
    test3 = 160*(6*((17*h)//7)-256-128)-8*n
    dimension = 112*k+n
    test4 = 113*t-dimension
    if not (gap > 0 and test1 > 66000 > 20*overhead+5+8 and
            diff > 0 and test2 > 109000 > 21*overhead+8 and
            64*35**7 < 64**7 and test3 > 10**9 and
            q/p > 2 and 3*113*n < 400000*2**20 and
            test4 == 2*h > 113*overhead+2+256+400000*20+8 and
            (2**128+1)*n < 2**254):
        raise ArithmeticError("restriction obstruction failed")
    print("Private-hit and truncation exponents exceed", int(test1), int(test2))
    print("Partition exponent net of all choices", test3)
    print("Excess over the number of variables after translation", test4)


if __name__ == "__main__":
    main()
