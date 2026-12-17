#!/usr/bin/env python3
"""Exact bounds and finite-field controls for dense-grid-fibres.md."""

import argparse
from collections import Counter, defaultdict
from itertools import combinations
from math import comb, prod

N = 1 << 30
D = (1 << 29) - 1
A = 549453955
GAP = A - D
BUDGET = 154095187621958656428822154526901524485
P = 65537


def check(ok, *detail):
    if not ok:
        raise ArithmeticError(detail)


def production():
    check(comb(130, 65) == 95067625827960698145584333020095113100 < BUDGET)
    price, where = max((comb(143, c) // (1 + c * (143 - c)), c) for c in range(144))
    check(price == 144749950953333286719520525668158497445 < BUDGET, price)
    check(where == 72)
    print("largest 143-site Johnson packing", price, where)
    for minimum, height in [(131, 5563429), (144, 5064819), (148, 4925421)]:
        cap = (N - 2) // ((3 * minimum + 1) // 2 - 4)
        dyadic = max(2**i for i in range(31) if minimum * 2**i <= N)
        check(dyadic == 2**22 < cap == height and 2 * cap < GAP, minimum, cap)
        for q in range(minimum, 257):
            top = (N - 2) // ((3 * q + 1) // 2 - 4)
            check(top <= height and 3 * q <= 2 * ((N - 2) // top + 4))
            check(3 * q > 2 * ((N - 2) // (top + 1) + 4))
        print("palette minimum, dyadic bound, sparse bound", minimum, dyadic, cap)
    price, where = max((comb(142, x) // comb(x + 2, 2), x) for x in range(55, 80))
    check(price == 143765831240169598872748338722085158787 < BUDGET and where == 70)
    print("quadratic multiplier cap", price, where)
    for surplus, expected in [
        (3, (5, 7, 148)),
        (4, (7, 10, 156)),
        (5, (10, 14, 163)),
        (6, (12, 17, 170)),
    ]:
        bounds = []
        for r in range(55, 80):
            s = 134 - r

            def first(x, shift):
                return next(
                    k for k in range(80) if comb(shift + k, x) > BUDGET * comb(x + surplus - 1, x)
                )

            k = first(s, 132 + 2 * surplus)
            w = first(r, 133 + surplus)
            bounds.append((k, w, 133 + k + w + surplus))
        minima = tuple(map(min, zip(*bounds)))
        check(minima == expected, surplus, minima)
        print("surplus, lower bounds on k, w, palette", surplus, *minima)


def inv(x):
    return pow(x % P, -1, P)


def evaluate(poly, x):
    v = 0
    for u in reversed(poly):
        v = (v * x + u) % P
    return v


def derivative(f):
    return tuple(i * f[i] % P for i in range(1, len(f)))


def vanisher(roots):
    f = [1]
    for x in roots:
        f = [(a - x * b) % P for a, b in zip([0] + f, f + [0])]
    return tuple(f)


def grid(n):
    check(65536 % n == 0 and n * (n + 1) < P)
    z = pow(3, 65536 // n, P)
    points = tuple(pow(z, i, P) for i in range(n))
    check(len(set(points)) == n and pow(z, n, P) == 1)
    return points


def row_pair(f, g):
    d = tuple((u - v) % P for u, v in zip(f, g))
    scale = inv(next(x for x in d if x))
    b = tuple(x * scale % P for x in d)
    i = b.index(1)
    a = tuple((u - f[i] * v) % P for u, v in zip(f, b))
    return a, b


def full_sets(points, a, b):
    h = len(a) - 1
    fibres = defaultdict(list)
    for x in points:
        u, v = evaluate(a, x), evaluate(b, x)
        check(u or v)
        fibres[u * inv(v) % P if v else None].append(x)
    return [tuple(xs) for xs in fibres.values() if len(xs) == h]


def score(points, a, b, full):
    n, h, q = len(points), len(a) - 1, len(full)
    excess = set(points).difference(*full)
    check(len(excess) == n - q * h)
    # Choose an affine chart avoiding all poles at grid sites.
    for lam in range(1, n + 2):
        den = tuple((u + lam * v) % P for u, v in zip(a, b))
        if all(evaluate(den, x) for x in points):
            break
    else:
        raise ArithmeticError("no affine chart")
    b = den
    da, db = derivative(a), derivative(b)
    dda, ddb = derivative(da), derivative(db)
    values = [evaluate(a, xs[0]) * inv(evaluate(b, xs[0])) % P for xs in full]
    check(len(set(values)) == q)
    for v, xs in zip(values, full):
        expected = -2 * sum(inv(v - w) for w in values if w != v) % P
        for x in xs:
            av, bv = evaluate(a, x), evaluate(b, x)
            jac = (evaluate(da, x) * bv - av * evaluate(db, x)) % P
            check(jac != 0 and (av - v * bv) % P == 0)
            dlog = (evaluate(dda, x) * bv - av * evaluate(ddb, x)) * inv(jac)
            dlog += 2 * sum(inv(x - y) for y in excess)
            dlog += 2 * (q - 1) * evaluate(db, x) * inv(bv)
            dlog -= (n - 1) * inv(x)
            check(dlog * bv**2 * inv(jac) % P == expected, n, h, q, x)


def check_dense(points, full, h):
    # Classify on the actual grid, without assuming a preferred coordinate.
    n, q = len(points), len(full)
    if 3 * q <= 2 * ((n - 2) // h + 4):
        return "sparse"
    check(n % h == 0)
    if all(len({pow(x, h, P) for x in xs}) == 1 for xs in full):
        check(q * h == n)
        return "cyclic"
    check(h % 2 == 0 and n - q * h in (0, h))
    powers = [{pow(x, h // 2, P) for x in xs} for xs in full]
    check(all(len(pair) == 2 for pair in powers))
    check(len({prod(pair) % P for pair in powers}) == 1)
    return "dihedral"


def finite_controls():
    for n, h in [(16, 2), (16, 3), (32, 2)]:
        points = grid(n)
        forms = [(frozenset(xs), vanisher(xs)) for xs in combinations(points, h)]
        pairs = {row_pair(a, b) for (s, a), (t, b) in combinations(forms, 2) if s.isdisjoint(t)}
        census, kinds, checked = Counter(), Counter(), Counter()
        for a, b in sorted(pairs):
            full = full_sets(points, a, b)
            q = len(full)
            check(q >= 2)
            census[q] += 1
            kinds[check_dense(points, full, h)] += 1
            if checked[q] < 12:
                score(points, a, b, full)
                checked[q] += 1
        check(sum(comb(q, 2) * m for q, m in census.items()) == comb(n, h) * comb(n - h, h) // 2)
        check(kinds["sparse"] > 0)
        print(
            "pencils", n, h, len(pairs), sorted(census.items()), dict(kinds), sum(checked.values())
        )
    kinds = Counter()
    for h in (2, 4, 8):
        points = grid(128)
        a = [0] * h + [1]
        b = [1] + [0] * h
        for i in range(3):
            if i:
                a[0] = pow(points[i], h // 2, P)
                b = [int(k == h // 2) for k in range(h + 1)]
            full = full_sets(points, a, b)
            kind = check_dense(points, full, h)
            check(kind == ("dihedral" if i else "cyclic"))
            kinds[kind, len(points) - h * len(full)] += 1
            score(points, a, b, full)
    print("positive controls by type and leftover sites", sorted(kinds.items()))


if __name__ == "__main__":
    argparse.ArgumentParser(description=__doc__, allow_abbrev=False).parse_args()
    production()
    finite_controls()
