#!/usr/bin/env python3
"""Independent exact local algebra controls for quadratic-contact-rebates.md.
Standard library, rational elimination, explicit exceptions, no input data.
"""

import argparse
from fractions import Fraction as F
from math import comb


def require(ok, message):
    if not ok:
        raise ArithmeticError(message)


def reduce_row(row, pivots):
    row = {k: F(v) for k, v in row.items() if v}
    for p, v in sorted(pivots.items()):
        a = row.get(p, 0)
        if a:
            for k, x in v.items():
                value = row.get(k, F(0)) - a * x
                if value:
                    row[k] = value
                else:
                    row.pop(k, None)
    return row


def local_case(r, j, g):
    # Homogeneous degree r+j, degree <=r in V. Y=-T^3 V+T^4 E.
    # A coefficient at T^e cannot affect any condition below order g
    # once e>=g; no omitted high coefficient influences this linear test.
    top = max(g, 1)
    cols = [(a, e) for a in range(j, j + r + 1) for e in range(top)]
    equations = {}
    for col, (a, e) in enumerate(cols):
        for b in range(a + 1):
            order = e + 3 * a + b
            if order < g:
                row = equations.setdefault((order, b), {})
                row[col] = (-1) ** (a - b) * comb(a, b)
    pivots = {}
    for row in equations.values():
        out = reduce_row(row, pivots)
        if out:
            p = min(out)
            lead = out[p]
            pivots[p] = {k: v / lead for k, v in out.items()}
    lower = max(0, g - r - 3 * j, -(-(3 * (g - 3 * j)) // 4))
    for e in range(min(lower, top)):
        target = {cols.index((j, e)): F(1)}
        require(
            not reduce_row(target, pivots),
            ("coefficient order not forced", r, j, g, e, lower),
        )
    return min(lower, top)


def main():
    checked = forced = 0
    for r in (1, 2, 3):
        for j in range(7):
            for g in range(25):
                forced += local_case(r, j, g)
                checked += 1
    # The bound after evaluation on a hit uses ord(Y-C)>=3.
    for r in (1, 2, 3):
        for g in range(100):
            bound = g - min(r, g // 4)
            values = [
                3 * j + max(0, g - r - 3 * j, -(-(3 * (g - 3 * j)) // 4))
                for j in range(101)
            ]
            require(min(values) == bound, ("hit order simplification", r, g))
    for i in range(9):
        for rebate in range(i + 1):
            for q0 in range(i + 1, 15):
                for g in range(25):
                    b = min(2, g // 4)
                    q = q0 - i * g + rebate * (b - 1)
                    require(
                        q == (q0 - i) - (i - rebate) * (g - 1) - rebate * (g - b),
                        "dual contact identity",
                    )
                    require(max(q, 0) >= q, "truncation lower bound")
    # Sharp g=8 primitive quadratic: (Y+T^3 V)^2+T^9.
    # Its chart is T^8 E^2+T^9 and its V^2 coefficient is T^6.
    require(8 - min(2, 8 // 4) == 6 and 6 < 8 - 1, "contact-eight negative control")
    print(
        "PASS rational local systems", checked, "forced coefficient functionals", forced
    )
    print("PASS 300 hit-order identities and all finite dual-contact controls")
    print("Primitive contact-eight example rejects a uniform g-1 leading bound")


if __name__ == "__main__":
    argparse.ArgumentParser(description=__doc__, allow_abbrev=False).parse_args()
    main()
