#!/usr/bin/env python3
"""Larger third-jet cuts for mca-quarter-cleared.md."""

import argparse

if __name__ == "__main__":
    argparse.ArgumentParser(description=__doc__, allow_abbrev=False).parse_args()

from copy import deepcopy
from fractions import Fraction
from math import ceil

import probe_mca_quarter_intervals as q

assert __debug__
A = 485653500
m, H, V, W, L, U, K = 2500000, 125000000000, 4413250, 2136000, 615000, 1226250, 1005250

uniform = deepcopy(q.uniform)
assert uniform[4][-1][3] == (217, 8, 4, 8)
uniform[4][-1][3] = (218, 8, 4, 8)
rows = q.rows.copy()
rows[2] = (*rows[2][:-2], 645, 6)
joint = q.joint.copy()
for idx, (hl, hu, i) in enumerate([(165, 177, 115392), (178, 212, 115390)], 5):
    rows[idx] = (4, 11, 11, hl, hu, 11, 14, W, L, H, U, V, i, 6)
    joint[idx] = (K, 1)


def cleared_price(row):
    w, dl, du, _hl, hu, lo, hi, ww, ll, hh, uu, vv, _i, b = row
    assert (W, L, H, U, V) == (ww, ll, hh, uu, vv)
    assert (w, dl, du, lo, hi, b) == (4, 11, 11, 11, 14, 6) and hu <= 212
    a, b, c = 211, 10, 2
    x, y, z = H + a * L, V + b * L, W + L
    gradient = (
        3 * c * c * (2 * b - c) * x
        + 6 * c * c * (a - b) * y
        + (6 * c * (2 * a * b - b * b) - 9 * a * c * c + Fraction(7, 2) * c**3) * z
    )
    assert q.k * a >= q.n - A + 1 and a > b > c
    price = (q.k + 4) ** 3 * ceil(gradient / 4)
    assert price == 131502973029030486382439218565820000000
    return price


if __name__ == "__main__":
    cleared = {5: cleared_price, 6: cleared_price}
    total = q.coverage(A, uniform, rows, joint, degree8=216, cleared=cleared)
    assert total == 153514922546951197825498705627755078668
    q.checks(A, uniform)
    orders = sum(
        q.check_row(j, *row, A=A, m=m if j in cleared else 100000, joint=joint)
        for j, row in enumerate(rows)
    )
    assert orders == 579
    print("orders, agreements, safe, first", orders, A, q.n - A, q.n - A + 1)
