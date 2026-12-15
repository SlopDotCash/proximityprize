#!/usr/bin/env python3
"""Exact finite identities behind paley-large-libraries.md.

No asymptotic estimate or analytic hypothesis is tested by finite sampling.
The cases with two, four and six rows use the same labelled matrices, including collisions.
"""

import argparse

if __name__ == "__main__":
    argparse.ArgumentParser(description=__doc__, allow_abbrev=False).parse_args()
from collections import Counter
from itertools import combinations, product
from math import comb, factorial, prod


def check(condition, detail):
    if not condition:
        raise ArithmeticError(detail)


def det(x, y):
    return x[0] * y[1] - x[1] * y[0]


def chi(x, p):
    z = pow(x, (p - 1) // 2, p)
    return -1 if z == p - 1 else z


def kernel(x):
    """Signed squarefree part. Zero columns are removed only for this count."""
    k = -1 if x < 0 else 1
    x = abs(x)
    f = 2
    while f * f <= x:
        while x % (f * f) == 0:
            x //= f * f
        f += 1
    return k * x


def check_matrix(matrix, rows, columns, p):
    a, b = len(rows), len(columns)
    gram = [sum(x * y for x, y in zip(s, t))
            for s, t in product(tuple(zip(*matrix)), repeat=2)]
    trace = sum(z**2 for z in gram)
    check(trace == sum(sum(x * y for x, y in zip(s, t))**2
                       for s, t in product(matrix, repeat=2)), "transpose")
    for h in (2, 4, 6):
        # Sum over sets of distinct rows, with h! orders for each set.
        distinct = 0
        for subset in combinations(range(a), h):
            products = [prod(det(rows[i], t) for i in subset) for t in columns]
            col = [prod(matrix[i][j] for i in subset) for j in range(b)]
            check(col == [chi(d, p) for d in products], (p, subset))
            distinct += factorial(h) * sum(col)**2
        total = sum(z**h for z in gram)
        check(0 <= total - distinct <= comb(h, 2) * a**(h - 1) * b**2,
              ("repeated rows", p, h))
        check(trace**(h // 2) <= b**(h - 2) * total, ("Jensen", p, h))
    return trace


def check_moments(values):
    # The r-fold convolution counts full square classes. Pairing two
    # independent r-tuples gives the exact 2r-th Walsh moment.
    classes = Counter(kernel(d) for d in values if d)
    primes = set()
    for d in classes:
        q = abs(d)
        if d < 0:
            primes.add(-1)
        j = 2
        while j * j <= q:
            if q % j == 0:
                primes.add(j)
                q //= j
            j += 1
        if q > 1:
            primes.add(q)
    variables = sorted(primes)
    factors = {d: [j for j, q in enumerate(variables)
                   if (d < 0 if q == -1 else d % q == 0)] for d in classes}
    degree = max(map(len, factors.values()), default=0)
    check(len(variables) <= 15, "finite test variable count")
    walsh = [sum(c * prod(signs[j] for j in factors[d]) for d, c in classes.items())
             for signs in product((-1, 1), repeat=len(variables))]
    conv = Counter({1: 1})
    for r in (1, 2, 3):
        tmp = Counter()
        for a, count in conv.items():
            for d, c in classes.items():
                tmp[kernel(a * d)] += c * count
        conv = tmp
        exact = sum(c**2 for c in conv.values())
        check(exact * len(walsh) == sum(w**(2*r) for w in walsh), "Walsh moment")
        check(exact <= (2*r-1)**(r*degree) * sum(c*c for c in classes.values())**r,
              "Bonami bound")


def main():
    rows = [(1, 0), (0, 1), (1, 1), (1, -1), (2, 3), (-3, 2), (7, 1)]
    columns = [(0, 1), (1, 0), (2, 1), (-2, 3), (1, 2), (1, -3), (3, 2)]
    count = 0
    for h in (2, 4, 6):
        for subset in combinations(rows, h):
            check_moments([prod(det(x, t) for x in subset) for t in columns])
            count += 1
    tests = collisions = 0
    for p in (3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 97):
        for a, b in ((rows, columns), (columns, columns), (rows[:5], columns[2:])):
            matrix = [[chi(det(x, t), p) for t in b] for x in a]
            trace = check_matrix(matrix, a, b, p)
            aa = [(2*x+y, x+y) for x, y in a]
            bb = [(2*x+y, x+y) for x, y in b]
            transformed = [[chi(det(x, t), p) for t in bb] for x in aa]
            check(trace == check_matrix(transformed, aa, bb, p), "projectivity")
            tests += 1
            collisions += any(det(x, y) % p == 0
                              for s in (a, b) for x, y in combinations(s, 2))
    check(collisions > 0 and tests > collisions, "missing reduction regimes")
    print(f"{tests} matrices and their projective images, {collisions} with collisions")
    print(f"{count} signed square-class distributions, moments 2, 4 and 6")


if __name__ == "__main__":
    main()
