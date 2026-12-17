#!/usr/bin/env python3
"""Degree-resolved contraction for rational pencils of height at most three.

Two independent ways of accumulating the dimensions are checked for every
split. See short-pencil-growth.md for the field and filtration arguments.
"""

import argparse
from math import comb

BUDGET = 154095187621958656428822154526901524485


def floor(i, j, p, q, strong):
    if min(i, j) == 1:
        return i + j - 1
    if i == 2:
        return j + min(j, p)
    if j == 2:
        return i + min(i, q)
    return i + j + min(i + j - 4 + int(strong), p + i - 4, q - 2)


def build(x, y, p, q, strong):
    """Unweighted and linearly weighted sums, with explicit degree checks."""
    total = {}
    weighted = {}
    layer = {}
    for i in range(1, x + 1):
        for j in range(1, y + 1):
            rank = floor(i, j, p, q, strong)
            assert i + j - 1 <= rank <= i * j
            v = [j] + [0] * (y - 1)
            if j >= 2:
                v[1] = i * j - rank
            if min(i, j) == 1:
                total[i, j] = j
                weighted[i, j] = j * j
            else:
                for degree in range(2, j):
                    v[degree] = layer[i - 1, j][degree] + layer[i, j - 1][degree - 1]
                debit = rank - floor(i - 1, j, p, q, strong) - 1
                total[i, j] = total[i - 1, j] + total[i, j - 1] - debit
                weighted[i, j] = (
                    weighted[i - 1, j] + weighted[i, j - 1] - (j - 1) * debit
                )
            layer[i, j] = v
            assert total[i, j] == sum(v)
            assert weighted[i, j] == sum((j - a) * v[a] for a in range(j))
    return total, weighted


def forward(n, m, table, b):
    """Use b locator slots. Check the stars-and-bars formula by iteration."""
    assert 2 <= b < n
    v = [table[n - b + 1, j] for j in range(1, m + 1)]
    for _ in range(b - 1):
        for j in range(1, m):
            v[j] += v[j - 1]
    bound = sum(
        comb(m - j + b - 2, b - 2) * table[n - b + 1, j] for j in range(1, m + 1)
    )
    assert v[-1] == bound
    return bound


def mixed_price(n, m, p, q, strong, is_msg):
    """Replay the finite mixed differences used in the Lean comparison."""
    ranks = {
        (i, j): floor(i, j, p, q, strong)
        for i in range(1, q + 3)
        for j in range(1, p + 3)
    }
    total = comb(n + m - 1, n)
    if is_msg:
        total += 2 * comb(n + m - 1, n + 1)
    for i in range(2, q + 3):
        for j in range(2, p + 3):
            diff = ranks[i, j] + ranks[i - 1, j - 1] - ranks[i - 1, j] - ranks[i, j - 1]
            if i > q or j > p:
                assert diff == 0
            if not is_msg and i > 7:
                continue
            top = n + m + 1 - i - j
            slot = n + 1 - i
            cost = comb(top, slot)
            if is_msg:
                cost = cost * (j - 1) + comb(top, slot + 1)
            total -= diff * cost
    return total


def check():
    # Constant rank floors work simultaneously for all smaller gains.
    # Oversizing the ambient spaces is avoided by indexing the actual sizes.
    for side, delta, strong in [
        ("message", 2, False),
        ("locator", 4, False),
        ("message", 3, True),
        ("locator", 5, True),
    ]:
        is_msg = side == "message"
        p, q = (7, 14) if is_msg else (8, 10)
        total, weighted = build(
            79 + (delta if is_msg else 0), 80 + (0 if is_msg else delta), p, q, strong
        )
        for gain in range(delta if strong else 1, delta + 1):
            rows = []
            for r in range(55, 80):
                m = 135 - r
                if is_msg:
                    num = weighted[r + gain, m]
                    assert num == mixed_price(r + gain, m, p, q, strong, True)
                    value = num // m
                    rows.append((value, r, None))
                else:
                    b = r - 6
                    num = forward(r, m + gain, total, b)
                    assert num == mixed_price(r, m + gain, p, q, strong, False)
                    value = num // (b + 1)
                    rows.append((value, r, b))
            price, r, b = max(rows)
            assert price < BUDGET
            print(
                side,
                "strong",
                strong,
                "gain",
                gain,
                "max",
                price,
                "r",
                r,
                "power",
                b,
                "margin",
                BUDGET - price,
            )
    # A degree-one pencil on the message side cannot have gain three.
    assert all(
        comb(134 + 12, 134 - r) <= BUDGET * comb(134 - r + 3, 3) for r in range(55, 80)
    )


if __name__ == "__main__":
    argparse.ArgumentParser(description=__doc__, allow_abbrev=False).parse_args()
    if not __debug__:
        raise SystemExit("Run with assertions enabled.")
    check()
