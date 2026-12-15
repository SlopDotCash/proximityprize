#!/usr/bin/env python3
"""Exact paired samples, their involution densities and the local marginal identity."""

import argparse

if __name__ == "__main__":
    argparse.ArgumentParser(description=__doc__, allow_abbrev=False).parse_args()

from collections import Counter
from itertools import permutations, product
from math import prod

from probe_paley_paired_involutions import canonical, character, image
from probe_paley_shift_multiplicities import require


def sample(p, rows, cols, scale, denominator, expected_maps):
    n = len(rows)
    require(len(cols) == n and len(set(rows) | set(cols)) == 2*n, "labels")
    matrix = [[character(p, x-y) for y in cols] for x in rows]
    if n == 19:
        for j in range(n):
            twist = -matrix[j][j]
            for i in range(n):
                val = character(n, i-j) if i != j else -1
                require(twist*matrix[i][j] == val, "signed column normalization")
                matrix[i][j] = val
    fibers = [Counter() for _ in range(4)]
    weights, dist = {}, Counter()
    total = mean = 0
    for i, j in permutations(range(n), 2):
        a, b = rows[i], rows[j]
        for k, l in product(range(n), repeat=2):
            c, d = cols[k], cols[l]
            C = c+d-a-b
            A = c*d-a*b
            B = C*a*b-A*(a+b)
            h = canonical(p, A, B, C)
            require(image(p, h, a) == b and image(p, h, c) == d, "exchange")
            block = matrix[i][k], matrix[i][l], matrix[j][k], matrix[j][l]
            sign = prod(block)
            require(sign == character(p, A*A+B*C), "corner identity")
            if k == l:
                w = scale
            elif sign < 0:
                w = 0
            elif n == 19:
                w = 36 if block[0] == block[3] == -block[1] == -block[2] else 45
            else:
                w = scale*2*(n-1)//(n-2)
            require(weights.setdefault(h, w) == w, "density depends on map alone")
            if p == 17:
                fixed = any(image(p, h, y) == y for y in cols)
                require(w == (1 if fixed else 3 if sign > 0 else 0), "fixed point rule")
            require(w == 0 or sign == 1, "positive support")
            draw = i, j, k, l
            for t in range(4):
                fibers[t][draw[:t]+draw[t+1:]] += w
            dist[w] += 1
            total += 1
            mean += sign
    for t, table in enumerate(fibers):
        length = n-1 if t < 2 else n
        require(len(table)*length == total, "all marginal fibers")
        require(set(table.values()) == {scale*length}, "exact marginal mass")
    require(mean*denominator == total if denominator else mean == 0, "independent mean")
    require(len(weights) == expected_maps, "map count")
    require(sum(w*count for w, count in dist.items()) == scale*total, "new mass")
    print(f"p={p} draws={total} maps={len(weights)} scaled weights={dict(dist)}")


def degree(table):
    result = Counter()
    for (a, b), mass in table.items():
        for i in a:
            result[0, i, b] += mass
        for j in b:
            result[1, a, j] += mass
    return {k: v for k, v in result.items() if v}


def replacement():
    # Twice the two signed triangles representing the endpoint degrees of (0,1).
    edge = {(0, 1): 2}
    lift = {(i, i+2): 1 for i in (0, 1)}
    lift.update({(i, i+4): 1 for i in (0, 1)})
    lift.update({(i+2, i+4): -1 for i in (0, 1)})
    terms = Counter()
    for x, y, coefficient in [(lift, edge, 1), (edge, lift, 1), (lift, lift, -1)]:
        for a, b in product(x, y):
            terms[a, b] += coefficient*x[a]*y[b]
    require(len(terms) == 48 and sum(map(abs, terms.values())) == 60, "variation")
    require(degree(terms) == degree({((0, 1), (0, 1)): 4}), "replacement marginals")
    for signs in product((-1, 1), repeat=4):
        for a, b in terms:
            require(prod(signs[2*(i % 2)+j % 2] for i, j in product(a, b)) == 1,
                    "sign on clone cell")


def reconstruction():
    for n in range(2, 10):
        signs = list(product((-1, 1), repeat=n))
        total = sum(abs(sum(r)) for r in signs)
        for row in signs:
            coeff = [0]*n
            for r in signs:
                dot = sum(x*y for x, y in zip(row, r))
                for j in range(n):
                    coeff[j] += r[j]*((dot > 0)-(dot < 0))
            require([v*n for v in coeff] == [x*total for x in row], "majority formula")


if __name__ == "__main__":
    replacement()
    reconstruction()
    sample(17, range(4), (4, 8, 12, 16), 1, 0, 49)
    sample(8191, range(8), (312, 270, 28, 29, 135, 18, 117, 305), 3, 0, 1006)
    sample(2147483647, range(19), (
        215789, 154039, 447770, 447771, 86887, 86888, 86889, 145844, 145845,
        145846, 145847, 145848, 519116, 661345, 215784, 45409, 215786, 215787, 411,
    ), 20, 361, 32490)
