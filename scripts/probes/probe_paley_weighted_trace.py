#!/usr/bin/env python3
"""Integer enclosures for the weighted fourth-trace inequality.

Each scalar is stored in units of 10^(-15). Python // rounds toward minus infinity.
Run with python3 scripts/probes/probe_paley_weighted_trace.py.
"""

import argparse

if __name__ == "__main__":
    argparse.ArgumentParser(description=__doc__, allow_abbrev=False).parse_args()

from fractions import Fraction
from itertools import product
from math import isqrt

from probe_paley_shift_multiplicities import require

S = 10**15


def up(a, b=S):
    return -(-a//b)


def root_up(x):
    return isqrt(x*S)+1


def exp_lo(x):
    # Nested Taylor sum through degree 17. Floor errors sum to less than
    # three units and the omitted tail is at most exp(1)/18! < one unit.
    require(0 <= x <= S, ("exp", x))
    z = S
    for k in range(17, 0, -1):
        z = S+x*z//(S*k)
    return z


def check(lam, target):
    d = 2*lam-S
    top = 2*lam-lam*lam//S
    H = min(top, up((d+root_up(2*(S-target)))**2))
    r0 = (S+isqrt((2*target-S)*S))//2
    require(r0 > top and S//2 <= lam < S, ("initial", lam, target))

    def excluded(a, b, l, u):
        # a <= r <= b and l <= w <= u
        P = a*(S*S-u*u)//S**2
        if P > H or a*S > S*S-l*l:
            return True
        R = min(up((S-a)**2), S-a*a//S-max(0, isqrt(P*S)-d)**2//(2*S))
        if R < 0:
            return True
        x, y = max(0, a*S//lam-S-u), up(b*S, lam)-S-l
        if y < 0:
            return True
        ex = exp_lo(x)
        W = lam*ex//(S-l)
        if W*W > b*S:
            return True
        # Lower bound on M, upper bound on the second moment N. The
        # integral defining each increases with both endpoint and w.
        ey = exp_lo(y)
        j0 = S*S//(ex+4)
        j1 = up(S*S, ey)
        j2 = S*S//(ey+4)
        M = lam*(x-up((S-j0)*S, S+l))//b
        if M <= 0:
            return False
        N = up(lam*(y-2*(S-j1)*S//(S+u)+up((S*S-j2*j2)*S, 2*(S+u)**2)), a)
        E = up(R*(H-P))
        lower = isqrt(a*a*P*M//S**2)-root_up(up(E*max(0, up(N*S, M)-M)))
        # The upper bound is on the square root of the same quantity.
        mass = S-W
        gap = S-2*b*(S-b)//S-target
        if gap < 0:
            return True
        upper = root_up(mass)
        if gap <= 2*mass:
            upper = min(upper, up(d*upper)+root_up(2*gap)-gap*S//(2*upper))
        return lower > upper

    pending = [(r0, S, 0, S-lam, 0)]
    count = depth = 0
    while pending:
        a, b, l, u, level = pending.pop()
        count += 1
        depth = max(level, depth)
        if excluded(a, b, l, u):
            continue
        require(level < 78, ("unresolved", lam, target, a, b, l, u))
        if 3*(b-a) > u-l:
            z = (a+b)//2
            pending.extend(((a, z, l, u, level+1), (z, b, l, u, level+1)))
        else:
            z = (l+u)//2
            pending.extend(((a, b, l, z, level+1), (a, b, z, u, level+1)))
    print(f"lambda={lam/S:g}  T={target/S:g}  boxes={count}  depth={depth}", flush=True)


def obstruction():
    a = [Fraction(z, 10**6) for z in (119670, 153560, 201008, 525762)]
    v, w = Fraction(187364, 10**6), Fraction(966648, 10**6)
    K = [[-1, 1, 1, 1], [1, v, 1, w], [1, 1, -1, 1], [1, w, 1, 1]]
    require(sum(a) == 1, "block mass")
    ids = range(4)
    lam = Fraction(1313, 2500)
    slacks = []
    for s in product((-1, 0, 1), repeat=4):
        z = sum(a[i]*abs(s[i]) for i in ids)
        h = [sum(K[i][j]*a[j]*s[j] for j in ids) for i in ids]
        for y in product((0, 1), repeat=4):
            r = sum(a[i]*y[i] for i in ids)
            if z*r > lam:
                loss = sum(a[i]*y[i]*h[i]**2 for i in ids)
                slacks.append(r*z*z-(z*r-lam)**2/r-loss)
    trace = sum(a[i]*a[j]*sum(a[k]*K[i][k]*K[j][k] for k in ids)**2
                for i in ids for j in ids)
    require(min(slacks) > Fraction(13, 10**6), "puncture slack")
    require(trace > Fraction(63905, 100000), "four-block trace")
    print(f"Four blocks: {len(slacks)} active tests, trace {float(trace):.10f}")


if __name__ == "__main__":
    obstruction()
    for left, right in [(50000, 62803), (50950, 63898), (52500, 65700), (55000, 68600),
                        (60000, 74200), (65000, 79500), (70000, 84500), (75000, 88850),
                        (80000, 92680)]:
        check(left*10**10, right*10**10)
