#!/usr/bin/env python3
"""Exact degree gaps and tangent dimension bounds for physical agreement patterns."""

from math import comb


def check(ok):
    if not ok:
        raise ArithmeticError("relation gap failed")


def minimum_sum(d, step):
    # Starting at the virtual endpoint d and stepping down as quickly as permitted.
    num = (d-1)//step+1
    return num*d-step*comb(num, 2)


def main():
    n = 2**30
    check(n*n < 2**254 and 1+n*n < 2**126)
    for den, t, result in [(2, 549453858, 152834), (4, 278921216, 69627),
                           (8, 142606336, 37957), (16, 71303168, 8793)]:
        d = t-n//den
        check(d > 0 and minimum_sum(d, result) > n-t >= minimum_sum(d, result+1))
        check(minimum_sum(d, result) == sum(range(d, 0, -result)))
        r = (n-t)//(d+1)
        cap = 1+(n-t)*r//(d+1)
        print("Rate 1/"+str(den), "velocity codimension at least", result,
              "closure population at most", cap)
        if den == 8:
            check(cap <= 12211)


if __name__ == "__main__":
    main()
