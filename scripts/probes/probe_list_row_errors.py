#!/usr/bin/env python3
"""Rational envelope for unequal classes with message-specific errors."""

from fractions import Fraction as Q
from math import ceil, comb, prod
from pathlib import Path

from probe_list_unequal_rows import B, EDGES, TIMES, UNIT, check, envelope, exp_bound, exp_up


DELTA = Q(1, 100)
MISSING = Q(1, 10)
LOSS = MISSING+DELTA+Q(1, 2**22)


def value(lo, hi, t, w, params):
    y, z, u = (Q(v, 10**7) for v in params)
    h = envelope(w, y, z, u)

    def endpoint(e):
        exponent = (256*u-(e+2-LOSS)*t-(224+e)*y+MISSING*max(y-u, 0)
                    +z*(5*(e+10*DELTA)**2+112+e/2))
        # 0.694 is an upper bound on log(2).
        factor = exp_up(Q(694, 1000)*4*(e+1)*DELTA/(1-2*DELTA))
        return (256*288+136*2**int(2*e)*factor)*exp_up(exponent)

    return ceil(h**256*max(endpoint(lo), endpoint(hi)))


def comparisons():
    # The last sum needs the zero and negative levels, even with poles.
    for r in range(1, 97):
        parity = [Q(0), Q(0)]
        for q in range(r):
            price = max([Q(0)]+[Q(1+2*k-3*q, comb(k, q+1)) for k in range(q+1, r+1)])
            parity[q % 2] += comb(r, q+1)*price
        cost = (129+4*r+max(parity))/(1-6*DELTA)
        check((cost-288)**3 <= 8*16**(r-1))
        check(r > 1 or cost < 150)
        check(289*(Q(r, 3)+2*DELTA) <= 287*Q(2*r, 3))
    check(exp_bound(Q(694, 1000), False) > 2*UNIT)
    check((256-32-MISSING-607*DELTA) >= 217)
    check(comb(34, 2)+46 == 607)
    check(6*44+1 > 256 and 6*28+1+5*28+1 > 256)
    check(4*114*10**36 < 3*B)
    zeros = [Q(32*256-217*i, 256-i) for i in range(28)]
    check(prod((256-a)/(34-a-Q(1, 2**22)) for a in zeros) < 114*10**36)
    for s in (Q(0), Q(1, 4)):
        v = Q(32, 28)-s
        check(Q(217**2, 273) > 217*s+Q(512, 7)*v+34*v**2)
    check(Q(217**2, 273) > Q(217, 2)+Q(256, 7)+Q(34, 4))
    # A low-index witness involving at most ten messages.
    check(2*(32*2**22-1) < 64*2**22)
    check((Q(223, 16)-10*DELTA)**2 > 5*(3+10*DELTA)**2+114)
    check(20*3**2 >= 112+32//2)
    for e in (3, 4):
        check(((224+e-MISSING)/16)**2 > 5*(e+10*DELTA)**2+112+Q(e, 2))


def main():
    comparisons()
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
        cost += Q(values[-1], 2+lo-LOSS)
        total += ceil(cost)
        print("Residual mass", lo, "to", hi, "upper bound", ceil(cost))
    print("Total", total)
    check(total < 114*10**36)


if __name__ == "__main__":
    main()
