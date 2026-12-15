#!/usr/bin/env python3
"""Finite checks of the periodic staircase bound. No dependencies beyond Python.

Test the global estimate on complete or sampled extended RS codes. Independently
check local staircase orders by truncated Taylor arithmetic on repeated signed
columns, including zeros and the point at infinity. No symbolic identities from
the proof are used to compute the determinants.
"""

import argparse

if __name__ == "__main__":
    argparse.ArgumentParser(description=__doc__, allow_abbrev=False).parse_args()

from itertools import combinations, product
from math import comb
from random import Random

from probe_paley_integral_rs import matrix, mul
from probe_paley_shift_multiplicities import require


def center(t, p):
    return (t + p // 2) % p - p // 2


def global_check():
    rng = Random(313)
    for p in (3, 5, 7, 11, 13, 17, 29, 43, 73):
        d = p // 2
        grid = [[pow(t, j, p) for j in range(d + 1)] for t in range(p)]
        if p <= 7:
            coeffs = product(range(p), repeat=d + 1)
        else:
            coeffs = ([rng.randrange(p) for _ in range(d + 1)] for _ in range(1000))
        words = checks = 0
        for c in coeffs:
            vals = [sum(a * b for a, b in zip(c, row)) for row in grid] + [c[-1]]
            x = [center(a, p) for a in vals]
            for r in range(2, max(map(abs, x)) + 2):
                widths = [r - (a - r) % 2 for a in x]
                o = widths.count(r - 1)
                lhs = sum(min(a * a, b * b) for a, b in zip(x, widths))
                require(lhs >= p * r + (2 * r - 1) * (r - o), ("truncation", p, x, r))
                checks += 1
            words += 1
        print(f"p={p} RS words={words} width inequalities={checks}")


def add_product(target, a, b, p, sign=1):
    """Add sign*a*b into a truncated Taylor polynomial, in place."""
    for i, u in enumerate(a):
        if u:
            for j in range(len(target) - i):
                target[i + j] = (target[i + j] + sign * u * b[j]) % p


def row_jets(p, c, t):
    """Elementary symmetric expansions through the largest required index."""
    d = p // 2
    width = (d + 1) ** 2 // 4 + 1
    limit = 2 * d - 1
    e = [[0] * width for _ in range(limit + 1)]
    e[0][0] = 1
    w = 0
    for u, a in enumerate(c):
        if not a:
            continue
        # Normalized linear factors in the row chart. Index p is infinity.
        if u == p:
            alpha, beta = (0, 1) if t == p else (1, 0)
        else:
            alpha, beta = (1, u) if t == p else ((t + u) % p, 1)
        w += a * center(pow(alpha, d, p), p)
        # Multiply by (1+sgn(a)*(alpha+beta*T)^d U)^abs(a), descending in U.
        for j in range(limit, 0, -1):
            for k in range(1, min(j, abs(a)) + 1):
                scale = comb(abs(a), k) * (-1 if a < 0 and k % 2 else 1) % p
                if not scale:
                    continue
                power = d * k
                jet = [
                    scale * comb(power, i) * pow(alpha, power - i, p) * pow(beta, i, p) % p
                    if i <= power else 0
                    for i in range(width)
                ]
                add_product(e[j], e[j - k], jet, p)
    return w, e


def determinant_jet(p, e, r):
    """Exterior expansion in row order. Only nonnegative e_j can be used."""
    size = r - 1
    width = len(e[0])
    partial = {0: e[0]}
    for i in range(1, size + 1):
        nxt = {}
        for mask, value in partial.items():
            for j in range(1, size + 1):
                bit = 1 << (j - 1)
                idx = r - 2 * i + j
                if idx < 0 or mask & bit:
                    continue
                sign = -1 if (mask >> j).bit_count() % 2 else 1
                dest = nxt.setdefault(mask | bit, [0] * width)
                add_product(dest, value, e[idx], p, sign)
        partial = nxt
    return partial[(1 << size) - 1]


def local_check():
    rng = Random(137)
    for p in (3, 5, 7, 11, 13, 17):
        cases = [
            [p + 1] + [0] * p,
            [p] * (p + 1),
            [(-1) ** u * (2 * p + u) for u in range(p + 1)],
            [2, -2] + [0] * (p - 2) + [p + 2],
        ]
        cases += [[rng.randrange(-3 * p, 3 * p + 1) for _ in range(p + 1)]
                  for _ in range(8)]
        wrapped = positive = tests = exact = 0
        for c in cases:
            for t in range(p + 1):
                w, e = row_jets(p, c, t)
                x = center(w, p)
                wrapped += (x - w) % 2
                for r in range(2, p // 2 + 2):
                    R = r - (x - r) % 2
                    order = max(0, R * R - x * x) // 4
                    jet = determinant_jet(p, e, r)
                    require(not any(jet[:order]), ("local order", p, c, t, r, x, order, jet))
                    require(bool(jet[0]) == (abs(x) >= r - 1), ("value", p, c, t, r, x))
                    tests += 1
                    positive += order > 0
                    exact += bool(jet[order]) and order > 0
        require(wrapped and positive, ("coverage", p))
        print(f"p={p} local tests={tests} positive bounds={positive} "
              f"exact positive orders={exact} parity-changing rows={wrapped}")


def offsets():
    """All two distinguished rows, third column and signs for six primes."""
    tests = 0
    for p in (7, 11, 13, 17, 19, 23):
        C = matrix(p)
        observed = set()
        for i, j in combinations(range(p + 1), 2):
            u, v = (-i) % p, (-j) % p if j < p else p
            for k in set(range(p + 1)) - {u, v}:
                for alpha, beta, gamma in product((1, -1), repeat=3):
                    s = [gamma * a for a in C[k]]
                    y = [2 * a + alpha * b + beta * c for a, b, c in zip(s, C[u], C[v])]
                    y[i] -= p * s[i]
                    y[j] -= p * s[j]
                    require(all(t % 2 == 0 and abs(t) < p for t in y), ("centering", p, y))
                    if p <= 11:
                        require(all(t % p == 0 for t in mul(C, y)), ("code", p, y))
                    delta = sum(map(abs, y)) // 2 - 2 * p
                    a, b = beta * C[i][v] * s[i], alpha * C[j][u] * s[j]
                    expected = -4 - a - b + int(a * b == (-1)**(p // 2))
                    require(delta == expected, ("weight", p, i, j, k, alpha, beta, gamma))
                    observed.add(delta)
                    tests += 1
        require(observed == ({-5, -4, -1} if p % 4 == 1 else {-6, -3, -2}), (p, observed))
    print(f"{tests} exact offsets")


if __name__ == "__main__":
    global_check()
    local_check()
    offsets()
