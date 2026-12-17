#!/usr/bin/env python3
"""Outward rational bounds for the interpolation clocks and two scales."""

from collections import defaultdict
from fractions import Fraction as Q
from functools import lru_cache
from math import comb, factorial, isqrt, prod

B = 154095187621958656428822154526901524485
UNIT = 10**24
THETA = Q(21, 100)


def check(test):
    if not test:
        raise ArithmeticError("fibre clock replay failed")


def ceil(a, b):
    return (a+b-1)//b


@lru_cache(maxsize=None)
def exp_bounds(x):
    """Taylor terms rounded out individually, plus one last term for the tail."""
    x = Q(x)
    check(0 <= x <= 70)
    if x > 35:
        lo, hi = exp_bounds(x/2)
        return lo*lo, hi*hi
    a, b = x.as_integer_ratio()
    lo = hi = lower = upper = UNIT
    for i in range(1, 151):
        lo = (lo*a)//(i*b)
        hi = ceil(hi*a, i*b)
        lower += lo
        upper += hi
    return Q(lower, UNIT), Q(upper+hi, UNIT)


def v_bound(b, up):
    return THETA*b/(exp_bounds(b)[int(not up)]-1)


def fourier(t):
    # min(1, sqrt(pi/8)*(1+theta)/sqrt(t))
    a = Q(627, 1000)**2*(1+THETA)**2/t
    return min(1, Q(isqrt(int(a*UNIT**2))+1, UNIT))


def clocks(n, s, g, q=36, cap=Q(86, 100)*B):
    check(exp_bounds(Q(1, 2))[0]*(1-THETA) > 1+THETA)
    check(v_bound(Q(1, 2), True) < THETA-THETA**2/2)
    check(Q(627, 1000)**2 > Q(22, 7)/8)
    check(1-1/exp_bounds(Q(1, 2))[1] < Q(395, 1000))
    check(Q(395, 1000)*n > q)
    first = Q(n, 2)*(Q(395, 1000)*n)**q/factorial(q)
    scale = n*(1+THETA)**s/THETA**q
    middle = 0
    mesh = 100
    for i in range(mesh//2, 8*mesh):
        b, c = Q(i, mesh), Q(i+1, mesh)
        left = exp_bounds((n-s)*v_bound(b, True))[1]/exp_bounds(g*b)[0]
        right = (1-1/exp_bounds(c)[1])**q*fourier(n*v_bound(c, False))
        middle += ceil(UNIT*(left*right).numerator, (left*right).denominator)
    middle = Q(middle, mesh*UNIT)*scale
    tail = scale*exp_bounds((n-s)*v_bound(8, True))[1]/(g*exp_bounds(8*g)[0])
    print("Clock parameters", n, s, g, "upper millionths of budget",
          *(1+int(x*10**6/B) for x in (first, middle, tail, first+middle+tail)))
    check(first+middle+tail < cap)
    return first+middle+tail


def collision(t, s):
    return Q(512, 7)*(t-s)+34*(t-s)**2


def excess(q):
    return sum(max(0, q-1-23*j) for j in range(1, q+1))


def projections():
    check(prod(Q(256*512-32*512-20*j, 2*512+202*j)
               for j in range(24)) < B)
    check(1+sum(min(93, 1+j*23) for j in range(1, 8)) > 512)
    for s, top in [(Q(1, 16), Q(32, 37)), (Q(1, 8), Q(3, 4)),
                   (Q(1, 4), Q(1, 2))]:
        margins = []
        for q in range(24, 93):
            m = 512+excess(q)
            check(q*q < 34*m)
            for t in (s, min(top, Q(32, q))):
                mass = 204+q*t
                margins.append(mass*(mass/m-s)-collision(t, s))
        print("Deck cap", s, "least pair margin", min(margins))
        check(min(margins) > 4)
    t, s = Q(3, 4), Q(1, 4)
    margin = min(2*s*(204+q*t-s*(512+excess(q)))-collision(t, s)
                 for q in range(24, 43))
    print("Three deck orbits per fibre, least pair margin", margin)
    check(margin > Q(19, 10))


def cuts():
    p = {(1, 1): 1}
    for level in range(7):
        squared = defaultdict(int)
        for (i, j), x in p.items():
            for (k, l), y in p.items():
                if i+k <= 34:
                    squared[i+k, j+l] += x*y
        if level < 4:
            squared[1, 0] += 1
        p = squared
    coeff = {j: x for (i, j), x in p.items() if i == 34}
    n = sum(coeff.values())
    count = sum(x*y for i, x in coeff.items() for j, y in coeff.items()
                if 20 <= i+j <= 24)
    check(n == 6155176696548 and count == 13316936274160501670552320)
    check(count > 2**75 * 256)
    check(n**3 < (2**64-n)**2)
    check(comb(74, 22) < 2**62 and comb(76, 24) < 2**66)
    check(8*sum(comb(128, i) for i in range(10, 13)) < 2**58)
    print("Tree cuts", count, "phase class at least", ceil(count, 256))


def main():
    for t, s, n, a, g in [(Q(32, 37), Q(1, 16), 295, 130, Q(2)),
                          (Q(7, 8), Q(1, 8), 292, 139, Q(9, 4))]:
        check(224/t+36 <= n and 2/t >= g)
        check((256*s+collision(t, s))/t**2 <= a)
        clocks(n, a, g)
    projections()
    cuts()


if __name__ == "__main__":
    main()
