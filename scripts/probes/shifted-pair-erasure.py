#!/usr/bin/env python3
"""Check the erased quartet interpolation and the gap on a 32-site fixture.

The probe uses small, schoolbook field arithmetic. The recursive matrix
algorithm and its fast implementation bounds are in shifted-pair-erasure.md.
"""
# SPDX-License-Identifier: MIT OR Apache-2.0

from argparse import ArgumentParser
from pathlib import Path
from runpy import run_path
from math import prod, comb
from collections import Counter
from probe_shifted_pair_rank import check, P1

earlier = run_path(str(Path(__file__).with_name("shifted-pair-extraction.py")))
add, mul, divrem, trim, value, interpolate, kernel, substitute = (
    earlier[k] for k in (
        "add", "mul", "divrem", "trim", "value", "interpolate", "kernel", "substitute"
    )
)


def example43():
    """Order-three construction on a non-subgroup grid."""
    p = 43
    z, r, s, a, b = 6, 2, 4, 40, 22

    def v(t):
        return (t+1)*(t-r)*(t-s) % p

    def B(x):
        return x*(v(1)+(x**3-1)*(a*x**3+b)) % p

    supports = [[x for x in range(p) if (v(x**3)+u*(x+u)*B(x)) % p == 0]
                for u in (0, 1, z, z*z % p)]
    check(all(len(S) == 9 for S in supports), supports)
    ordinary = sorted(set().union(*supports) | {0})
    check(len(ordinary) == 31, ordinary)
    center = {x: -prod(x-t for t in ordinary if t not in supports[0])*pow(B(x), -1, p) % p
              if x in supports[0] else 0 for x in ordinary}
    heads = []
    for S in supports:
        sites = [x for x in ordinary if x not in S]
        f = interpolate(p, sites, [center[x] for x in sites])
        check(len(f) <= 15 and [x for x in ordinary if value(p, f, x) != center[x]] == S,
              "fourth head")
        heads.append(f)
    return center, heads


def matrix_product(p, a, b):
    def dot(row, column):
        result = []
        for f, g in zip(row, column):
            result = add(p, result, mul(p, f, g))
        return result
    return [[dot(row, column) for column in zip(*b)] for row in a]


def identity(size):
    return [[[1] if i == j else [] for j in range(size)] for i in range(size)]


def residue(p, mat, modulus):
    return [[divrem(p, f, modulus)[1] for f in row] for row in mat]


def jet(p, row, x, y, r, t):
    """Coefficient of U^r V^t in Q(x+U, y+V)."""
    return sum(c*comb(i, r)*comb(j, t)*pow(x, i-r, p)*pow(y, j-t, p)
               for j, f in enumerate(row) if j >= t
               for i, c in enumerate(f) if i >= r) % p


ORDERS = [(r, t) for t in range(3) for r in range(3-t)]


def multiply_leaf(p, x, y, base, shift):
    """Return the row multiplier, leaving the new weighted degrees in shift."""
    change = identity(5)
    for r, t in ORDERS:
        vals = [jet(p, row, x, y, r, t) for row in base]
        j = min((i for i in range(5) if vals[i]), key=lambda i: (shift[i], i))
        for matrix in (base, change):
            for i in range(5):
                if i != j and vals[i]:
                    c = -vals[i]*pow(vals[j], -1, p) % p
                    matrix[i] = [add(p, a, b, c) for a, b in zip(matrix[i], matrix[j])]
            matrix[j] = [mul(p, a, [-x, 1]) for a in matrix[j]]
        shift[j] += 1
    return change


def product_tree(p, points):
    if len(points) == 1:
        x, y = points[0]
        f = [-x, 1]
        return mul(p, mul(p, f, f), f), x, y
    mid = len(points)//2
    left = product_tree(p, points[:mid])
    right = product_tree(p, points[mid:])
    return mul(p, left[0], right[0]), left, right


def update(p, tree, base, shift):
    mod, left, right = tree
    if len(mod) == 4:
        return multiply_leaf(p, left, right, base, shift)
    a = update(p, left, residue(p, base, left[0]), shift)
    right_base = residue(p, matrix_product(p, a, base), right[0])
    b = update(p, right, right_base, shift)
    return matrix_product(p, b, a)


def interpolant(p, points, h):
    shift = [j*(2*h-2) for j in range(5)]
    original = shift[:]
    rows = update(p, product_tree(p, points), identity(5), shift)
    check(sum(shift)-sum(original) == 6*len(points), "determinant degree")
    for i, row in enumerate(rows):
        actual = max((len(f)-1+original[j], j) for j, f in enumerate(row) if f)
        check(actual == (shift[i], i), "shifted leading position")
        check(not any(jet(p, row, x, y, r, t) for x, y in points for r, t in ORDERS),
              "mixed Hasse condition")
    return rows[shift.index(min(shift))], min(shift)


def monic(p, row):
    check(row[-1], "value degree dropped")
    out = []
    for f in row:
        q, rem = divrem(p, f, row[-1])
        check(not rem, "content")
        out.append(q)
    return out


def recover_factors(p, coeffs, points, h):
    """Small exact control. Lift one digit at a time using the local parameter."""
    heads = []
    for d in range(4, 0, -1):
        for x, y in points:
            actual = [value(p, q, x) for q in coeffs]
            t = (-actual[-2]-(d-1)*y) % p
            if t == y:
                continue
            want = [-t % p, 1]
            for _ in range(d-1):
                want = mul(p, want, [-y, 1])
            if actual == want:
                break
        else:
            raise ArithmeticError("no simple branch")
        inv = pow(t-y, -(d-1), p)
        f, power = trim([t]), [1]
        for _ in range(1, 2*h-1):
            power = mul(p, power, [-x, 1])
            q, rem = divrem(p, substitute(p, coeffs, f), power)
            check(not rem, "Taylor expansion")
            f = add(p, f, power, -inv*value(p, q, x))
        check(not substitute(p, coeffs, f), "not a polynomial root")
        heads.append(tuple(f))
        out = [coeffs[-1]]
        for g in reversed(coeffs[1:-1]):
            out.append(add(p, g, mul(p, f, out[-1])))
        coeffs = out[::-1]
    return sorted(heads)


def count_labels(p, grid, pair, heads, h):
    u, v = pair
    labels = set()
    for f in heads:
        core = []
        extra = []
        for x in grid:
            y = value(p, f, x)
            a, b = (u[x]-x*y) % p, (v[x]-y) % p
            if a == b == 0:
                core.append(x)
            elif b:
                z = -a*pow(b, -1, p) % p
                check((u[x]+z*v[x]-(x+z)*y) % p == 0, "fresh match")
                extra.append(z)
        check(len(core) == 3*h-2 and len(core) >= 2*h, "core size")
        labels.update(extra)
    return labels


def direction(p, xs, rows, k):
    for s in (1, 2):
        constraints = []
        for u, v in rows:
            columns = []
            for w in (u, v):
                for i in range(s+1):
                    ys = [w[x]*pow(x, i, p) % p for x in xs]
                    f = interpolate(p, xs, ys)
                    columns.append(f[k+s:]+[0]*(len(xs)-max(k+s, len(f))))
            constraints.extend(zip(*columns))
        basis = kernel(p, constraints)
        if basis:
            check(len(basis) == 1, "direction not unique")
            a, b = basis[0][:s+1], basis[0][s+1:]
            roots = [x for x in xs if value(p, a, x) == value(p, b, x) == 0]
            check(len(roots) == s-1, "unexpected number of holes")
            if roots:
                a = divrem(p, trim(a), [-roots[0], 1])[0]
                b = divrem(p, trim(b), [-roots[0], 1])[0]
            return roots, a+[0]*(2-len(a)), b+[0]*(2-len(b))
    raise ArithmeticError("missing direction")


def fixture():
    p, h, hole = 43, 8, 5
    center, heads = example43()
    grid = sorted(list(center)+[hole])
    u = {x: x*y % p for x, y in center.items()} | {hole: 0}
    v = center | {hole: 32}
    labels = count_labels(p, grid, (u, v), heads, h)
    check(len(labels) == 34, labels)
    classes = Counter()
    for erased in [None]+grid:
        xs = [x for x in grid if x != erased]
        holes, a, b = direction(p, xs, [(u, v)], 2*h)
        check(holes == ([] if erased == hole else [hole]), "hole detection")
        check(a[0] and a[1] == b[0] == (a[0]+b[1]) % p == 0, "wrong direction")
        points = [(x, v[x]) for x in xs if x not in holes]
        row, weight = interpolant(p, points, h)
        check(weight <= 8*h-2, weight)
        got = recover_factors(p, monic(p, row), points, h)
        check(got == sorted(map(tuple, heads)), got)
        singles = [x for x in grid if len({value(p, f, x) for f in got}) == 4]
        check(singles == [hole], "reconstruction of erased hole")
        for x, y in center.items():
            counts = Counter(value(p, f, x) for f in got)
            check([v for v, n in counts.items() if n >= 2] == [y], "center recovery")
        classes[weight] += 1
    check(classes == {61: 6, 62: 27}, classes)
    print("F_43, 32 sites, 34 certified labels, all 33 erasure patterns", sorted(classes.items()))


def check_negative():
    # A different field and grid. Compare minimal degrees against independent
    # elimination on the full matrix of mixed Taylor constraints.
    p, h = P1, 8
    z = next(pow(a, (p-1)//32, p) for a in range(2, p) if pow(a, (p-1)//2, p) == p-1)
    for missing in [None, 2, 17]:
        points = [(pow(z, i, p), (i**5+7*i+11) % p) for i in range(1, 32) if i != missing]
        _, weight = interpolant(p, points, h)
        check(weight == (65 if missing is None else 64), "unexpected minimum")
        for w in (weight-1, weight):
            powers = [(i, j) for j in range(5) for i in range(w+1-j*(2*h-2))]
            rows = [[comb(i, r)*comb(j, t)*pow(x, i-r, p)*pow(y, j-t, p) % p
                     if i >= r and j >= t else 0 for i, j in powers]
                    for x, y in points for r, t in ORDERS]
            check(bool(kernel(p, rows)) == (w == weight), "minimal weighted degree")
        print("P1, mu_32, erased", missing, "minimum", weight)


if __name__ == "__main__":
    ArgumentParser(description=__doc__, allow_abbrev=False).parse_args()
    fixture()
    check_negative()
