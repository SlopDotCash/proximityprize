#!/usr/bin/env python3
"""Replay the three exact Stepanov bounds and the trace-involution controls."""

import argparse
from itertools import product

P = 998244353
CERTIFICATES = (
    (1, 512, 102, 4, 8, 29, 215),
    (1, 1024, 146, 6, 12, 53, 350),
    (2, 1024, 113, 8, 14, 40, 1132),
)


def check(ok, *evidence):
    if not ok:
        raise ArithmeticError(evidence)


def verify_bounds():
    for d, n, i, j, k, order, cap in CERTIFICATES:
        exponents = [a + n * b for a, b in product(range(i), range(j + 1))]
        check(len(set(exponents)) == len(exponents) <= n)
        check(max(exponents) < P and order < P)
        variables = len(exponents) * (k + 1)
        conditions = sum(d * (i - 1) + 4 * d * s + 1 for s in range(order))
        degree = d * (max(exponents) + n * k)
        check(conditions < variables and degree // order == cap)
        print(
            "d,N,variables,conditions,degree,order,cap",
            d,
            n,
            variables,
            conditions,
            degree,
            order,
            cap,
        )
    check(215 < 2 * 142 and 350 < 4 * 142 and 1132 < 8 * 142)


def grid(n, sign):
    r = pow(3, (P - 1) // (2 * n), P)
    xs = [pow(r, i, P) for i in range(int(sign == -1), 2 * n, 2)]
    check(len(set(xs)) == n and all(pow(x, n, P) == sign % P for x in xs))
    return xs


def trace_grid(sign):
    pairs = {}
    for x in grid(1024, sign):
        pairs.setdefault((x + pow(x, -1, P)) % P, []).append(x)
    interior = {s: xs for s, xs in pairs.items() if len(xs) == 2}
    check(len(interior) == (511 if sign == 1 else 512))
    return interior


def controls():
    # All affine involutions with two marked arguments, counted by their sum.
    for sign in (1, -1):
        points = trace_grid(sign)
        sums = {}
        for s, t in product(points, repeat=2):
            if s != t:
                b = (s + t) % P
                sums[b] = sums.get(b, 0) + 1
        largest = max((count, b) for b, count in sums.items() if b)
        check(sums[0] >= 510 and 4 * largest[0] <= 1132, sign, largest)
        b = largest[1]
        recovered = set()
        for s in points:
            t = (b - s) % P
            if s == t or t not in points:
                continue
            for x, y in product(points[s], points[t]):
                v, w = y * pow(x, -1, P) % P, x * y % P
                check(pow(v, 1024, P) == pow(w, 1024, P) == 1)
                check(b * w * pow((v + 1) * (w + 1), -1, P) % P == x)
                check(v * x % P == y)
                recovered.add((v, w))
        check(len(recovered) == 4 * largest[0])
        # Sample the pole at each branch value as well as ordinary poles.
        maximum = 0
        for pole in (-2, 2, 0, 1, 7, 11):
            counts = {}
            for s, t in product(points, repeat=2):
                if s != t:
                    delta = (s - pole) * (t - pole) % P
                    if delta:
                        counts[delta] = counts.get(delta, 0) + 1
            for delta, count in counts.items():
                # The branch-set-preserving case has a projective lift.
                if delta == (pole * pole - 4) % P or (pole == 0 and delta == 4):
                    continue
                check(4 * count <= 1132, sign, pole, delta, count)
                maximum = max(maximum, count)
        print(
            "sign,interior,negation,moving affine,other sampled poles",
            sign,
            len(points),
            sums[0],
            largest[0],
            maximum,
        )
    for n in (512, 1024):
        xs = grid(n, 1)
        maximum = 0
        for pole in (-2, 0, 1, 2, 7, 11):
            counts = {}
            for x, y in product(xs, repeat=2):
                if x != y:
                    delta = (x - pole) * (y - pole) % P
                    if delta:
                        counts[delta] = counts.get(delta, 0) + 1
            if pole == 0:
                check(max(counts.values()) == n)
            else:
                maximum = max(maximum, max(counts.values()))
        check(maximum <= (215 if n == 512 else 350))
        print("cyclic grid, nonzero sampled pole maximum", n, maximum)


if __name__ == "__main__":
    argparse.ArgumentParser(description=__doc__, allow_abbrev=False).parse_args()
    verify_bounds()
    controls()
