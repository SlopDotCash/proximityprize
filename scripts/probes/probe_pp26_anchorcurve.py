#!/usr/bin/env python3
"""Exact regressions for one extra jet condition in rational pencil chains.

Standalone standard library. The all-field theorem is proved in
pp26-anchorcurve.md; finite-field matrices are checks, not field transfer.
No agreement list or improved production threshold is claimed.
"""

if __name__ == "__main__":
    import argparse

    argparse.ArgumentParser(description=__doc__, allow_abbrev=False).parse_args()

from fractions import Fraction
from itertools import combinations_with_replacement
from math import comb

BLS = 52435875175126190479447740508185965837690552500527637822603658699938581184513
BUDGET = BLS // 2**128


def reduce(x, p):
    return x % p if p else Fraction(x)


def rref(matrix, p, ncols=None):
    a = [[reduce(x, p) for x in row] for row in matrix]
    n = len(a[0]) if a else ncols
    assert n is not None
    pivots = []
    for col in range(n):
        k = next((i for i in range(len(pivots), len(a)) if a[i][col]), None)
        if k is None:
            continue
        h = len(pivots)
        a[h], a[k] = a[k], a[h]
        inv = pow(a[h][col], -1, p) if p else 1 / a[h][col]
        a[h] = [reduce(x * inv, p) for x in a[h]]
        for i in range(len(a)):
            if i != h and a[i][col]:
                c = a[i][col]
                a[i] = [reduce(x - c * y, p) for x, y in zip(a[i], a[h])]
        pivots.append(col)
    return a, pivots


def kernel(matrix, ncols, p):
    rows, pivots = rref(matrix, p, ncols)
    out = []
    for col in range(ncols):
        if col in pivots:
            continue
        v = [0] * ncols
        v[col] = 1
        for row, pivot in zip(rows, pivots):
            v[pivot] = reduce(-row[col], p)
        out.append(v)
    return out


def rank(rows, p):
    return len(rref(rows, p)[1])


def mul(f, g, p):
    out = [0] * (len(f) + len(g) - 1)
    for i, x in enumerate(f):
        for j, y in enumerate(g):
            out[i + j] = reduce(out[i + j] + x * y, p)
    return out


def value(f, x, p):
    out = 0
    for c in reversed(f):
        out = reduce(out * x + c, p)
    return out


def monomials(indices):
    indices = list(indices)
    return [[int(i == j) for i in range(max(indices) + 1)] for j in indices]


def cut(space, points, p):
    relations = kernel([[value(f, x, p) for f in space] for x in points], len(space), p)
    return [
        [reduce(sum(c * f[i] for c, f in zip(v, space)), p) for i in range(len(space[0]))]
        for v in relations
    ]


def tensor_dimension(a, u, v, p):
    """Direct kernel of every diagonal on the orbit-sum symmetric basis.

    No factorial division, and no chain-dimension formula, enters this check.
    """
    if a == 0:
        return len(v)
    source = list(combinations_with_replacement(range(len(u)), a))
    target = list(combinations_with_replacement(range(len(u)), a - 1))
    slots = {indices: i for i, indices in enumerate(target)}
    size = len(u[0]) + len(v[0]) - 1
    ncols = len(source) * len(v)
    matrix = [[0] * ncols for _ in range(len(target) * size)]
    products = [[mul(f, g, p) for g in v] for f in u]
    for col, indices in enumerate(source):
        for t in set(indices):
            tail = list(indices)
            tail.remove(t)
            start = slots[tuple(tail)] * size
            for ell in range(len(v)):
                for d, c in enumerate(products[t][ell]):
                    matrix[start + d][col * len(v) + ell] = c
    return ncols - rank(matrix, p)


def parents(r, m):
    assert r >= 13 and m >= 13
    return (monomials([0, 3, *range(5, r + 3)]), monomials([0, 3, *range(6, m + 4)]))


def tensor_checks():
    checks = 0
    for p in (101, 1009, 1000003, BLS):
        for r, m in ((13, 17), (67, 67)):
            u, v = parents(r, m)
            c = cut(u, list(range(1, r - 1)), p)
            assert len(c) == 2
            for a, j in ((1, 6), (1, 13), (2, 10), (2, 13), (3, 14), (3, 17)):
                e = cut(v, list(range(10, 10 + m - j)), p)
                assert len(e) == j and len(set(x % p for x in range(10, 10 + m - j))) == m - j
                actual = tensor_dimension(a, c, e, p)
                expected = j - 4 * a - 1
                assert actual == expected, (p, r, m, a, j, actual, expected)
                checks += 1
                if a == 2 and j == 13:
                    assert actual == 4 > max(0, j - 5 * a)
    # Rational, rather than modular, matrices are an independent field check.
    u, v = parents(13, 13)
    c = cut(u, list(range(1, 12)), 0)
    for a, j in ((1, 6), (2, 10), (2, 13)):
        e = cut(v, list(range(20, 20 + 13 - j)), 0)
        assert tensor_dimension(a, c, e, 0) == j - 4 * a - 1
        checks += 1
    print("diagonal tensor matrices:", checks, "; witness W_2(C,V_13)=4 > 3")


def trim(f):
    f = list(f)
    while len(f) > 1 and not f[-1]:
        f.pop()
    return f


def remainder(f, g, p):
    f, g = trim(f), trim(g)
    assert any(g)
    while any(f) and len(f) >= len(g):
        c = f[-1] * pow(g[-1], -1, p) % p
        shift = len(f) - len(g)
        for i, x in enumerate(g):
            f[i + shift] = (f[i + shift] - c * x) % p
        f = trim(f)
    return f


def coprime(f, g, p):
    while any(g):
        f, g = g, remainder(f, g, p)
    return len(trim(f)) == 1


def quadratic_pencils(p):
    # All two-dimensional subspaces of polynomials of degree <=2, once each.
    for a in range(p):
        for b in range(p):
            yield [[1, 0, a], [0, 1, b]]
    for a in range(p):
        yield [[1, a, 0], [0, 0, 1]]
    yield [[0, 1, 0], [0, 0, 1]]


def growth_checks():
    checks = 0
    for p in (2, 3, 5, 7, 11):
        pencils = list(quadratic_pencils(p))
        assert len(pencils) == p * p + p + 1
        v = parents(13, 13)[1]
        for pencil in pencils:
            if not coprime(*pencil, p):
                continue
            actual = rank([mul(f, g, p) for f in pencil for g in v], p)
            assert actual >= len(v) + 3
            checks += 1
        x_pencil = [[1, 0, 0], [0, 1, 0]]
        assert rank([mul(f, g, p) for f in x_pencil for g in v], p) == 16
    # These arithmetic guards are the all-height reduction, not a search
    # over a bounded list of rational functions.
    for m in range(13, 200):
        q = (m - 1) // 2
        assert m - 2 * q >= 1 and 3 * q > m + 3
    print("exhaustive coprime quadratic pencil matrices:", checks)


def production_inputs():
    assert BUDGET == 154095187621958656428822154526901524485
    n, D, A = 2**30, 2**29 - 1, 549453955
    e = n - A
    for r in range(61, 73):
        m = 134 - r
        u_exp = {0, 3} | set(range(5, r + 3))
        v_exp = {0, 3} | set(range(6, m + 4))
        assert len(u_exp) == r and len(v_exp) == m
        assert max(u_exp) < D < n < BLS and max(v_exp) < e
        assert {0, 6, 7}.issubset(u_exp & v_exp)
        assert len({a + b for a in u_exp for b in u_exp}) == 2 * r + 2
        assert len({a + b for a in v_exp for b in v_exp}) == 2 * m + 3
        assert len(v_exp | {a + 1 for a in v_exp}) == m + 3
        assert len(u_exp | {a + 1 for a in u_exp}) == r + 3
        assert max(u_exp) - (r - 2) == 4
        assert max(v_exp) - (m - 2) == 5
        assert 3 * ((m - 1) // 2) > m + 3
    # Distinguish these spaces from an actual agreement list: this probe
    # constructs no received word and asserts no shared-label key equation.
    print("all twelve dimension-133 splits satisfy the stated space inputs")


def main():
    if not __debug__:
        raise SystemExit("Assertions must be enabled")
    production_inputs()
    growth_checks()
    tensor_checks()
    print("PASS exact pencil-chain obstruction; no list threshold claimed")


if __name__ == "__main__":
    main()
