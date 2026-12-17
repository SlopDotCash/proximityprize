#!/usr/bin/env python3
"""Certify the stopping-time integral for arbitrary sizes of 256 classes.

All upper and lower bounds are rational. The companion file supplies
candidate parameters, not trusted bounds. No solver is needed.
"""

from fractions import Fraction as Q
from math import ceil, comb, prod
from pathlib import Path


UNIT = 10**45
STEPS = 80
B = 154095187621958656428822154526901524485
EDGES = [Q(i, 2) for i in (8, 11, 13, 15, 18, 21, 24, 28, 34, 42, 52, 64)]
TIMES = [Q(i, 100) for i in (50, 65, 80, 93, 105, 117, 130, 145, 161, 179,
                              199, 221, 246, 274, 305, 340, 380, 425, 475, 530, 600)]


def check(test):
    if not test:
        raise ArithmeticError("unequal-class certificate failed")


def exp_bound(x, upper=True):
    """Return an outward rounded bound on UNIT * exp(x) for small x."""
    v = x / Q(2**STEPS)
    check(abs(v) < 1)
    if upper:
        a = ceil(UNIT / (1-v))
        for _ in range(STEPS):
            a = (a*a+UNIT-1)//UNIT
    else:
        a = (UNIT*(1+v))//1
        for _ in range(STEPS):
            a = a*a//UNIT
    return a


def exp_up(x):
    """Handle large negative exponents without absolute underflow."""
    if x < 0:
        return Q(UNIT, exp_bound(-x, False))
    return Q(exp_bound(x), UNIT)


def terminal():
    for r in range(1, 97):
        parity = [Q(0), Q(0)]
        for q in range(r):
            price = max([Q(0)]+[Q(1+2*k-3*q, comb(k, q+1)) for k in range(q+1, r+1)])
            parity[q % 2] += comb(r, q+1)*price
        cap = 129+4*r+max(parity)
        check((cap-270)**3 <= 8*16**(r-1))
    # log(4) >= 4 * (1/3 + (1/3)^3/3 + (1/3)^5/5)
    log_four = 4*sum(Q(1, j*3**j) for j in (1, 3, 5))
    check(512 < 136*log_four*Q(exp_bound(Q(1), False), UNIT))
    check(224**2 > 256*(5*4**2+112+2))
    # At symmetry ≤ 1/4 use v ≤ 1-s and maximize the convex quadratic
    # in s at the endpoints. L ≤ 256 and L ≥ 224.
    for s in (Q(0), Q(1, 4)):
        check(224*s+Q(512, 7)*(1-2*s)+34*(1-2*s)**2 <= 112)


def envelope(w, y, z, u):
    """Bound exp(-u b)(1-exp(-w b)) + exp((y-u)b-z b^2) on [0,infty)."""
    check(u > 0 and z > 0 and (w is None or w > 0))
    step = Q(1, 160)
    first = exp_bound(-u*step)
    decay = 0 if w is None else exp_bound(-w*step, False)
    ratio = exp_bound((y-u)*step-z*step**2)
    delta = exp_bound(-2*z*step**2)
    # f and g are upper bounds, v is a lower bound.
    f = g = UNIT
    v = 0 if w is None else UNIT
    largest = 0
    for _ in range(ceil(8/(step*u))+1):
        largest = max(largest, (f*(UNIT-v)+UNIT-1)//UNIT+g)
        f = (f*first+UNIT-1)//UNIT
        v = v*decay//UNIT
        g = (g*ratio+UNIT-1)//UNIT
        ratio = (ratio*delta+UNIT-1)//UNIT
    peak = exp_up(max(y-u, Q(0))**2/(4*z))
    curvature = (0 if w is None else (u+w)**2)+2*z*peak
    return max(Q(largest, UNIT)+curvature*step**2/8, exp_up(Q(-8))+peak)


def value(lo, hi, t, w, params):
    y, z, u = (Q(v, 10**7) for v in params)
    h = envelope(w, y, z, u)
    def endpoint(e):
        exponent = 256*u-(e+2)*t-(224+e)*y+z*(5*e**2+112+e/2)
        return (256*270+136*2**int(2*e))*exp_up(exponent)
    return ceil(h**256*max(endpoint(lo), endpoint(hi)))


def sample():
    check(25*43*10**36 < 7*B)
    n = 1532
    count = sum(comb(n, j)*7**j*18**(n-j) for j in range(n-768, n+1))
    check(2**202*comb(1536, 4)*count < 25**n)
    check(513*Q(93, 100)**1534+Q(1, 2**202) < Q(1, 2**128))
    check(prod((224+2*j)/(2+2*j-Q(1, 2**22)) for j in range(16)) < 2**67)
    check(100*2**67 < B and 513*Q(8, 100)**1534 < Q(1, 2**202))
    check(Q(94387, 100000)**1536+Q(1, 2**201) < Q(1, 2**128))


def main():
    sample()
    terminal()
    data = Path(__file__).with_name("list_unequal_rows_dual.txt").read_text()
    rows = [[int(x) for x in line.split()] for line in data.splitlines() if line.strip()]
    specs = [(0, TIMES[0]), (TIMES[0], TIMES[1]), (TIMES[1], TIMES[2])]
    specs += [(t, t) for t in TIMES[2:]] + [(6, None)]
    check(len(rows) == len(specs)*(len(EDGES)-1) and all(len(r) == 3 for r in rows))
    total = 0
    params = iter(rows)
    for lo, hi in zip(EDGES, EDGES[1:]):
        values = [value(lo, hi, t, w, next(params)) for t, w in specs]
        cost = sum((w-t)*v for (t,w),v in zip(specs[:3], values[:3]))
        for a, b, x, y in zip(TIMES[2:], TIMES[3:], values[3:], values[4:]):
            cost += (b-a)*(x+y)*exp_up(32*((b-a)/a)**2)/2
        cost += Q(values[-1], 2+lo)
        total += ceil(cost)
        print("Residual mass", lo, "to", hi, "upper bound", ceil(cost))
    print("Total", total, "minimum budget", B)
    h = 2**22
    check(total < 43*10**36)
    check(total*(Q(2*h, 2*h-1))**256 < 43*10**36 and 3*43*10**36 < B)
    # Extract a direction from a positive dimensional solution space.
    zeros = [Q(32*256-224*i,256-i) for i in range(28)]
    dim_cap = Q(1)
    for a in zeros:
        dim_cap *= (256-a)/(34-a-Q(1,h))
    check(dim_cap < 43*10**36)
    check(29+5*46 > 256 and 256+45+1-29 == 273)
    for s in (Q(0), Q(1, 4)):
        v = Q(32, 28)-s
        check(Q(224**2, 273) > 224*s+Q(512, 7)*v+34*v**2)
    check(Q(224**2, 273) > 112+Q(256, 7)+Q(34, 4))


if __name__ == "__main__":
    main()
