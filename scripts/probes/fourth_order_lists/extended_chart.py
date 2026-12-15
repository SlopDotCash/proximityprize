"""Exact profile checks for extended-taylor-chart.md.

Run python3 scripts/probes/fourth_order_lists/extended_chart.py.
The order-four bound applies outside the common order-four factors.
"""

import argparse

if __name__ == "__main__":
    argparse.ArgumentParser(description=__doc__, allow_abbrev=False).parse_args()
from fractions import Fraction
from math import prod

from capcore import budget_of, dsip, n

# denominator, agreements, multiplicity, derivative weight cap, total jet
# degree cap, weight slope, block rank allowance, exact source surplus
THREE = {
    "bls": [
        (2, 726849192, 438, 252, 589, 46, 26646216132, 31776337984),
        (4, 480188073, 431, 345, 770, 43, 55735294130, 230824635871),
        (8, 317739608, 466, 450, 1101, 49, 131244852088, 183792648317),
        (16, 211714767, 513, 573, 1618, 60, 307337127177, 2434702977624),
    ],
    "255": [
        (2, 726826611, 449, 259, 604, 45, 30326399618, 48676875491),
        (4, 480164645, 442, 353, 790, 43, 62807543283, 65237565068),
        (8, 317721721, 476, 461, 1126, 49, 146933084899, 1190704397590),
        (16, 211700686, 526, 588, 1659, 60, 348826530553, 1627110031376),
    ],
}
FOUR = {
    "bls": [
        (2, 724211336, 157, 108, 210, 47, 2023435067, 116980206804),
        (4, 475801635, 146, 138, 257, 46, 3768395503, 82925068253),
        (8, 312875924, 149, 170, 347, 52, 7936612141, 113715042426),
        (16, 207236022, 157, 206, 482, 60, 17383834329, 62410843389),
    ],
    "255": [
        (2, 724156916, 161, 110, 215, 48, 2289264490, 122572240910),
        (4, 475739721, 150, 140, 265, 45, 4231647046, 73038694691),
        (8, 312819419, 153, 173, 356, 53, 8990785475, 119922222760),
        (16, 207193882, 160, 210, 492, 60, 19447724597, 224158177999),
    ],
}


def counts(d, k, A, m, W, v):
    """Return the exact source dimension and the sum of block minima."""
    width = W + m + 1
    prev = [[0] * width for _ in range(d + 1)]
    source = rank = 0
    for t in range(v + 1):
        row = [min(t + 1, j) for j in range(width)]
        for i in range(2, d + 1):
            # C_i(t,j) = C_{i-1}(t,j) + C_i(t-1,j-i).
            last = prev[i]
            row = row[:i] + [row[j] + last[j-i] for j in range(i, width)]
            prev[i] = row
        source += row[W+1] * (m*A - (k-1)*t)
        for y in range(t-m+1, W+1):
            cols = row[W+1] - row[max(0, y)]
            rows = row[m+y-t] - row[max(0, y-t)]
            rank += min(rows, cols)
    return source, rank


def charge(d, k, A, W, v, b):
    """Return the new charge and the same bound with all z eliminated."""
    J = 10*v + b*W
    ordinary = 1 + 2*k*(v-1)
    new = old = v*(v+1)*ordinary**2
    for i in range(3, d+1):
        weights = [10 + j*b for j in range(i+1)]
        wi = weights[-1]
        M = prod(weights)
        assert J >= wi
        E = wi + k*(b + J-wi)
        F = wi + k*(b + 2*(J-wi))
        graph = E**2 * (E + 3*k*(J+b))
        singular = v*J**(i-1)*F**2
        new += Fraction(J**(i-2)*graph + singular, M)
        old += Fraction(J**(i-2)*F**3 + singular, M)
    P = dsip(A, k, 3)
    return P*new, P*old


def verify(d, key, den, A, m, W, v, b, allowance, surplus):
    k = n // den
    assert d+2 <= k <= A <= n and (k-1)*v < m*A
    source, rank = counts(d, k, A, m, W, v)
    assert rank == allowance and source - n*rank == surplus > 0
    if d == 4:
        # Rules out an F(X)-line as the full span of the kernel.
        assert surplus > m*A
    new, old = charge(d, k, A, W, v, b)
    assert new <= budget_of(key) < old
    print(key, den, "errors", n-A, "rank", rank, "surplus", surplus,
          "ceiling", -(-new.numerator // new.denominator))


if __name__ == "__main__":
    for order, data in [(3, THREE), (4, FOUR)]:
        print("order", order, "whole list" if order == 3 else "outside common order-four factors")
        for label, profiles in data.items():
            for profile in profiles:
                verify(order, label, *profile)
