#!/usr/bin/env python3
"""Independent exact replay of the general joint-cap product rank theorem.

Reads only the seven integral input tables from ThirdJointProductWitness.lean.
Builds substitution by the multinomial theorem and optimizes products by a
finite resource recurrence, independently of the closed seven-term minimum.
No production MCA or LIST endpoint is inferred.
"""

import ast
from collections import defaultdict
from functools import cache
from itertools import product
from math import factorial
from pathlib import Path
import re

from flint import fmpq_mat, nmod_mat

ZERO = (0, 0, 0, 0)
SOURCE = (
    Path(__file__).resolve().parents[2]
    / "ArkLib/Research/ProximityGap/Frontier/ThirdJointProductWitness.lean"
)


def weight(e):
    return e[1] + 2 * e[2] + 3 * e[3]


def key(e):
    return weight(e), e[2], e[3]


@cache
def exponents(t):
    return tuple(
        (t - i - j - l, i, j, l)
        for i in range(t + 1)
        for j in range(t - i + 1)
        for l in range(t - i - j + 1)
    )


def mul(a, b):
    out = defaultdict(int)
    for e, x in a.items():
        for f, y in b.items():
            out[tuple(u + v for u, v in zip(e, f))] += x * y
    return {e: x for e, x in out.items() if x}


@cache
def image_monomial(e):
    s, i, j, l = e
    out = {}
    for a, b, c, d in exponents(s):
        coefficient = factorial(s) // (factorial(a) * factorial(b) * factorial(c) * factorial(d))
        out[(a + i, b + j, c + l, d)] = (-1) ** (b + d) * coefficient
    return out


def image(p):
    out = defaultdict(int)
    for e, coefficient in p.items():
        for f, value in image_monomial(e).items():
            out[f] += coefficient * value
    return {e: value for e, value in out.items() if value}


def gain(s, i, j, b, q):
    return min(3 * s, 3 * b, b + i + j, (6 * b + 3 * i) // 4, s + 2 * q, b + 2 * q, b + q + i // 2)


def parents():
    text = SOURCE.read_text()
    found = re.findall(r"def parent([defPQRT]) : Data :=\s*(\[.*?\])", text, re.S)
    assert len(found) == 7
    result = []
    expected = ((1, 0, 1), (2, 1, 2), (3, 1, 3), (1, 1, 2), (2, 1, 3), (2, 1, 3), (1, 1, 3))
    for (name, raw), costs in zip(found, expected):
        entries = ast.literal_eval(raw.replace("\n", " "))
        p = {tuple(e): coefficient for e, coefficient in entries}
        assert len(p) == len(entries)
        e = min(p, key=key)
        assert p[e] == 1
        transformed = image(p)
        b = max(map(weight, p)) - weight(e)
        q = max(a[2] + a[3] for a in p) - e[2] - e[3]
        g = min(map(weight, transformed)) - e[2] - 2 * e[3]
        assert (b, q, g) == costs, name
        assert all(sum(a) == sum(e) for a in p)
        result.append((p, e, b, q, g))
    return result


PARENTS = parents()


@cache
def optimal(resources):
    s, i, j, b, q = resources
    options = [(0, ())]
    for index, (_, e, wb, wq, g) in enumerate(PARENTS):
        costs = e[:3] + (wb, wq)
        if all(a >= c for a, c in zip(resources, costs)):
            v, chain = optimal(tuple(a - c for a, c in zip(resources, costs)))
            options.append((v + g, chain + (index,)))
    return max(options)


def witness(e, chain):
    p, residual = {ZERO: 1}, list(e)
    for index in chain:
        parent, leading, _, _, _ = PARENTS[index]
        residual = [a - b for a, b in zip(residual, leading)]
        assert min(residual) >= 0
        p = mul(p, parent)
    return mul(p, {tuple(residual): 1})


def check_products():
    count = 0
    for resources in product(range(5), repeat=5):
        g, chain = optimal(resources)
        assert g == gain(*resources)
        s, i, j, b, q = resources
        l = (s + i + j + b + q) % 2
        e = (s, i, j, l)
        p = witness(e, chain)
        assert p[e] == 1 and min(p, key=key) == e
        assert all(
            sum(a) == sum(e)
            and weight(e) <= weight(a) <= weight(e) + b
            and a[2] + a[3] <= j + l + q
            for a in p
        )
        transformed = image(p)
        assert transformed and min(map(weight, transformed)) >= j + 2 * l + g
        count += 1
    print("integral product/support/contact certificates:", count)


def band(t, lo, w, cap):
    return [e for e in exponents(t) if lo <= weight(e) <= w and e[2] + e[3] <= cap]


def check_block(t, lo, w, cap, c, fields):
    source = band(t, lo, w, cap)
    pivots = []
    for e in source:
        g, chain = optimal(e[:3] + (w - weight(e), cap - e[2] - e[3]))
        assert g == gain(*e[:3], w - weight(e), cap - e[2] - e[3])
        if e[2] + 2 * e[3] + g >= c:
            p = witness(e, chain)
            assert set(p) <= set(source)
            assert all(weight(a) >= c for a in image(p))
            pivots.append((e, p))
    pivots.sort(key=lambda ep: key(ep[0]))
    for i, (e, p) in enumerate(pivots):
        assert p[e] == 1
        assert all(q.get(e, 0) == 0 for _, q in pivots[i + 1 :])
    rows = [e for e in exponents(t) if weight(e) < c]
    matrix = [[image_monomial(e).get(a, 0) for e in source] for a in rows]
    bound = len(source) - len(pivots)
    for characteristic in fields:
        if not rows or not source:
            rank = 0
        elif characteristic == 0:
            rank = fmpq_mat(matrix).rank()
        else:
            rank = nmod_mat(
                [[x % characteristic for x in row] for row in matrix], characteristic
            ).rank()
        assert rank <= bound, (t, lo, w, cap, c, characteristic, rank, bound)
    return len(source), len(pivots), bound


def main():
    if not __debug__:
        raise RuntimeError("Assertions are required")
    check_products()
    count = 0
    # Lower cutoffs vary independently; include empty and full truncations.
    for t in range(5):
        for w in range(3 * t + 1):
            for lo in sorted({0, w // 2, w, w + 1}):
                for cap in range(t + 1):
                    for c in sorted({0, t, 2 * t + 1, 3 * t + 1}):
                        check_block(t, lo, w, cap, c, (0, 2, 3, 65537))
                        count += 1
    assert check_block(16, 10, 18, 5, 16, (0, 2, 3, 65537)) == (168, 12, 156)
    print("exact rational and finite-field block checks:", count + 1)
    print("PASS: general product mechanism replayed; no MCA/LIST/P2 cutoff claimed")


if __name__ == "__main__":
    main()
