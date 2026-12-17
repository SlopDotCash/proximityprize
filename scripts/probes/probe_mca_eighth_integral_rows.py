#!/usr/bin/env python3
"""Derive and check the two integer recovery forms for each normalized block."""

from collections import defaultdict
from fractions import Fraction as F
from math import comb, lcm

WEIGHTED_ROWS = (
    (
        {"110": 1, "010": -3, "100": 4, "000": -12},
        {"300": 1, "200": -2, "100": 2, "000": -2},
    ),
    (
        {
            "210": 1,
            "200": 1,
            "010": 3,
            "400": 1,
            "020": 2,
            "100": -4,
            "101": 2,
            "000": 30,
            "001": -8,
        },
        {"300": 1, "200": -1, "400": -1, "100": -2, "101": 1, "000": 10, "001": -3},
    ),
    (
        {
            "120": 2,
            "100": 4,
            "201": 3,
            "210": 3,
            "101": -3,
            "310": 1,
            "400": 2,
            "020": 4,
            "010": -1,
            "001": 15,
            "000": -30,
            "011": 5,
        },
        {
            "300": 1,
            "201": -2,
            "100": -4,
            "101": 3,
            "310": -1,
            "400": -2,
            "120": -1,
            "210": -1,
            "010": 1,
            "001": -5,
            "011": -1,
            "000": 10,
        },
    ),
    (
        {"201": 2, "210": 2, "111": 1, "120": 2},
        {"300": 1, "030": 1, "120": 1, "210": 1},
    ),
)


def check_weighted_rows():
    tests = 0
    for a, pair in enumerate(WEIGHTED_ROWS):
        low = 0 if a == 3 else 6 - a
        for target, row in zip(((1, 1, 1), (0, 3, 0)), pair, strict=True):
            for i in range(7):
                for j in range(4):
                    for ell in range(2):
                        if not low <= i + 2 * j + 3 * ell <= 6:
                            continue
                        val = 0
                        for monomial, price in row.items():
                            b, c, e = map(int, monomial)
                            if b + 2 * c + 3 * e > a + 3:
                                raise ArithmeticError((a, target, monomial))
                            b -= j
                            c -= ell
                            if min(b, c) >= 0 and b + c + e <= i:
                                val += (
                                    price
                                    * (-1) ** c
                                    * comb(i, b)
                                    * comb(i - b, c)
                                    * comb(i - b - c, e)
                                )
                        if val != int((i, j, ell) == target):
                            raise ArithmeticError((a, target, i, j, ell, val))
                        tests += 1
    if tests != 108:
        raise ArithmeticError(("weighted checks", tests))
    return tests


def monomials(index, last, a):
    return sorted(
        (i, j, last_exp)
        for last_exp in range(last + 1)
        for j in range(index // 2 + 1)
        for i in range(index + 1)
        if index - a <= i + 2 * j + 3 * last_exp <= index
    )


def table(index, last, a, limit):
    out = defaultdict(dict)
    cols = monomials(index, last, a)
    for col in cols:
        i, j, last_exp = col
        for b in range(i + 1):
            for c in range(i - b + 1):
                for e in range(i - b - c + 1):
                    x, y, z = j + b, last_exp + c, e
                    if x + 2 * y + 3 * z > limit:
                        continue
                    out[x, y, z][col] = F(
                        (-1) ** c * comb(i, b) * comb(i - b, c) * comb(i - b - c, e)
                    )
    return cols, dict(
        sorted(
            out.items(),
            key=lambda v: (sum((j + 1) * w for j, w in enumerate(v[0])), v[0]),
        )
    )


def add(v, u, k):
    for r, x in u.items():
        t = v.get(r, 0) + k * x
        if t:
            v[r] = t
        else:
            v.pop(r, None)


def solve(rows, target):
    piv = {}
    for idx, orig in rows.items():
        v = orig.copy()
        expr = {idx: F(1)}
        while v:
            j = min(v)
            a = v[j]
            if j not in piv:
                piv[j] = (
                    {k: t / a for k, t in v.items()},
                    {k: t / a for k, t in expr.items()},
                )
                break
            r, s = piv[j]
            add(v, r, -a)
            add(expr, s, -a)
    v = {target: F(1)}
    expr = {}
    while v:
        j = min(v)
        if j not in piv:
            return None
        a = v[j]
        r, s = piv[j]
        add(v, r, -a)
        add(expr, s, a)
    check = {}
    for idx, k in expr.items():
        add(check, rows[idx], k)
    if check != {target: F(1)}:
        raise ArithmeticError((target, check))
    den = lcm(*(x.denominator for x in expr.values()))
    return den, {"".join(map(str, k)): int(v * den) for k, v in expr.items()}


def derive():
    den = 1
    cnt = 0
    for a in range(7):
        cols, rows = table(6, 1, a, a + 3)
        for key, k in [("Q", (1, 1, 1)), ("R", (0, 3, 0))]:
            r = solve(rows, k)
            if not r:
                raise ArithmeticError((key, a))
            d, vec = r
            den = lcm(den, d)
            cnt += 1
            print(a, key, d, vec)
    if (cnt, den) != (14, 1):
        raise ArithmeticError("nonintegral elimination")
    print("identities", cnt, "denominator", den)


if __name__ == "__main__":
    print("weighted integral identities", 8, "monomial checks", check_weighted_rows())
    derive()
