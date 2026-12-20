#!/usr/bin/env python3
"""Rational verification of the clipped prefix constants and three-row identities."""

import argparse

if __name__ == "__main__":
    argparse.ArgumentParser(description=__doc__, allow_abbrev=False).parse_args()

from fractions import Fraction as F
from itertools import product

from probe_paley_shift_multiplicities import require


def verify_constants():
    z = F(333, 500)
    c = (z-F(1, 4))/z**2
    x = F(3, 4)/(z-F(1, 4))
    y = (x-1)/(x+1)
    # log x = 2 atanh y. Bound the tail from y^11 by a geometric series.
    upper = 2*(sum(y**k/k for k in range(1, 11, 2)) + y**11/(11*(1-y*y)))
    k2 = c*z+upper/4
    k4 = c*c*z+(1/(z-F(1, 4))-F(4, 3))/16
    require(0 < y < 1 and k2 < F(772, 1000) and k4 < F(653, 1000), "integrals")
    require(F(772, 1000)*c > F(724, 1000), "clip threshold")
    print(f"Upper bound for K2: {k2}. Exact K4: {k4}.")


def check_rows(rows):
    # Independently flip the columns to normalize the first row.
    n = len(rows[0])
    gram = [[F(sum(a*b for a, b in zip(u, v)), n) for v in rows] for u in rows]
    q = [sum(t*t for t in g)/3 for g in gram]
    T = sum(q)/3
    S = 0
    D = 0
    for i, j in product(range(3), repeat=2):
        sign = 1 if gram[i][j] >= 0 else -1
        g = abs(gram[i][j])
        c = sign*sum(a*b for a, b in zip(gram[i], gram[j]))/3
        s = q[i]+q[j]
        agree = [t for t in range(n) if rows[i][t] == sign*rows[j][t]]
        score = sum(F(sum(rows[i][t]*row[t] for t in agree), n)**2 for row in rows)/3
        require(4*score == s+2*c and s-2*c <= (1-g)**2, "partition")
        error = max(F(0), 4*score-1-2*g)
        d = 1-g*g-s+2*g*c
        require(2*s <= 2+g*g+error and (1-g*g)*(s-1) <= 2*d+2*error, "pair")
        D += d/9
        S += g*c/9
    require(D == 1-3*T+2*S, "trace")


if __name__ == "__main__":
    verify_constants()
    count = 0
    for n in range(1, 6):
        for u, v in product(product((-1, 1), repeat=n), repeat=2):
            check_rows(((1,)*n, u, v))
            count += 1
    print(f"Checked {count} three-row tables up to column flips.")
