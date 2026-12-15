#!/usr/bin/env python3
"""Test conditional affine maps and the determinant contribution to paired walks."""

import argparse

if __name__ == "__main__":
    argparse.ArgumentParser(description=__doc__, allow_abbrev=False).parse_args()

from collections import Counter
from itertools import permutations, product
from math import prod

from probe_paley_paired_involutions import canonical, character
from probe_paley_shift_multiplicities import require


def normalize(p, g):
    inv = pow(next(x for x in g if x % p), -1, p)
    return tuple(x*inv % p for x in g)


def compose(p, g, h):
    a, b, c, d = g
    e, f, k, l = h
    return normalize(p, (a*e+b*k, a*f+b*l, c*e+d*k, c*f+d*l))


def parity(p, g):
    a, b, c, d = g
    return character(p, a*d-b*c)


def group(p):
    identity = (1, 0, 0, 1)
    G = {normalize(p, g) for g in product(range(p), repeat=4) if parity(p, g)}
    require(len(G) == p*(p*p-1), "projective group order")
    roots = Counter(compose(p, h, h) for h in G)
    for g in G:
        a, b, c, d = g
        if g == identity:
            count = p*p+1
        elif ((a-d)**2+4*b*c) % p == 0:
            count = 1
        else:
            count = 1+parity(p, g)
        require(roots[g] == count, "square roots")
    return G, roots


def affine(p):
    for d, e in permutations(range(p), 2):
        vals = [i for i in range(p) if i not in (d, e)]
        require(len({(a-e)*pow(a-d, -1, p) % p for a in vals}) == len(vals),
                "injective slope")
        for a, b in permutations(vals, 2):
            u = (a-e)*pow(a-d, -1, p)
            for z in range(p):
                left = ((a-e)*(b-e)*z+e-d)*pow((a-d)*(b-d), -1, p)
                right = (1+u*((b-e)*z-1))*pow(b-d, -1, p)
                require((left-right) % p == 0, "relative map")
    cell = {(1+x*y, x+z+x*y*z, y, 1+y*z)
            for x, y, z in product(range(p), repeat=3) if y}
    cell = {tuple(x % p for x in g) for g in cell}
    require(len(cell) == p*p*(p-1), "unipotent product count")
    require(all((a*d-b*c) % p == 1 and c for a, b, c, d in cell), "large cell")


def paired(p, a, b, c, d):
    C = c+d-a-b
    A = c*d-a*b
    B = C*a*b-A*(a+b)
    r, s, t = canonical(p, A, B, C)
    h = (r, s, t, -r % p)
    eta = character(p, (a-c)*(b-c)*(a-d)*(b-d))
    require(parity(p, h) == character(p, -1)*eta, "corner sign")
    for x, y in [(i, 1) for i in range(p)]+[(1, 0)]:
        u, v = r*x+s*y, t*x-r*y
        left = character(p, (a-c)*(u-a*v)*(u-c*v))
        right = character(p, (b-d)*(x-b*y)*(x-d*y))
        require(left == character(p, -1)*eta*right, "crossed transport")
    return h, eta


def cycles(p, m, n, k):
    G, roots = group(p)
    row = list(permutations(range(m), 2))
    col = list(product(range(m, m+n), repeat=2))
    data = {(r, s): paired(p, *r, *s) for r, s in product(row, col)}
    gram = {(r, t): sum(data[r, s][1]*data[t, s][1] for s in col)
            for r, t in product(row, repeat=2)}
    identity = (1, 0, 0, 1)
    law = Counter()
    trace = 0
    for rows in product(row, repeat=k):
        edges = list(zip(rows, rows[1:]+rows[:1]))
        trace += prod(gram[r, t] for r, t in edges)
        for cols in product(col, repeat=k):
            g = identity
            for (r, t), s in zip(edges, cols):
                g = compose(p, g, data[r, s][0])
                g = compose(p, g, data[t, s][0])
            law[g] += 1
    total = (len(row)*len(col))**k
    require(sum(law.values()) == total, "walk mass")
    require(sum(parity(p, g)*law[g] for g in G) == trace >= 0, "scalar trace")
    residual = {g: len(G)*law[g]-total-parity(p, g)*trace for g in G}
    require(max(map(abs, residual.values())) == residual[identity], "positive trace bound")
    square_count = sum(roots[g]*law[g] for g in G)
    require(abs(square_count-total-trace) <= residual[identity], "square count error")
    print(f"p={p} k={k} walks={total} returns={law[identity]} trace numerator={trace}")


if __name__ == "__main__":
    for prime in (5, 7, 11, 13):
        affine(prime)
    for params in [(5, 2, 3, 3), (7, 3, 3, 3), (11, 3, 4, 2), (13, 4, 4, 2)]:
        cycles(*params)
