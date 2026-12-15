#!/usr/bin/env python3
"""Exact finite checks for geometric branch points and adaptive Paley rows."""

import argparse
from itertools import combinations, product


def check(test, label):
    if not test:
        raise AssertionError(label)


def support_test(a):
    """Generate the endpoint orbit in even subsets modulo the all-ones vector."""
    d = a[-1]
    even = (1 << len(a)) - 1
    pivots = {}

    def add(v):
        while v:
            i = v.bit_length() - 1
            if i not in pivots:
                pivots[i] = v
                return True
            v ^= pivots[i]
        return False

    # An endpoint vector generates the full quotient exactly when its orbit
    # together with the constants spans the even subspace.
    add(even)
    add(1 | (1 << (len(a)-1)))
    edges = [[] for _ in range(d+1)]
    for i, j in combinations(range(len(a)), 2):
        edges[a[j]-a[i]].append((1 << i) + (1 << j))
    while True:
        old = len(pivots)
        for v in list(pivots.values()):
            for graph in edges:
                image = 0
                for e in graph:
                    if (e & v).bit_count() == 1:
                        image ^= e
                add(image)
        if old == len(pivots):
            break
    check(len(pivots) == len(a)-1, ("distance span", a))

    # The parity formula for moving the last branch to infinity. Test the
    # distance operators individually. The valuation formula is linear.
    last = len(a)-1
    for gap in range(1, d+1):
        lam = [int(d-x == gap) for x in a[:last]]
        for i in range(last):
            v = (1 << i) | (1 << last)
            original = moved = simplified = 0
            for e in edges[gap]:
                if (v & e).bit_count() == 1:
                    original ^= e
            for j in range(last):
                if i != j and (sum(lam) + (abs(a[i]-a[j]) == gap) + lam[i] + lam[j]) % 2:
                    moved ^= (1 << i) | (1 << j)
                if i != j and abs(a[i]-a[j]) == gap:
                    simplified ^= (1 << i) | (1 << j)
                if i != j and lam[j]:
                    simplified ^= (1 << j) | (1 << last)
            check(original == simplified, ("star pairs", a, gap, i))
            check(simplified ^ moved in (0, even), ("inertia", a, gap, i))


def check_curves(p, length=4, r=2):
    """The signed off-diagonal expansion including repeated exponent labels."""
    def chi(x):
        v = pow(x, (p-1)//2, p)
        return -1 if v == p-1 else v

    total = all_rows = 0
    for u in range(1, p):
        sites = [pow(u, j, p) for j in range(length)]
        if len(set(sites)) < length:
            continue
        mat = [[chi(x-t) for t in sites] for x in range(p)]
        for x, y in combinations(range(p), 2):
            total += 2*sum(a*b for a, b in zip(mat[x], mat[y]))**(2*r)
        for js in product(range(length), repeat=2*r):
            def term(row):
                value = 1
                for j in js:
                    value *= row[j]
                return value
            values = [term(row) for row in mat]
            all_rows += sum(values)**2 - sum(v*v for v in values)
    check(total == all_rows, ("Gram trace", p))


def check_projective(p):
    """In a nonsplit torus, compare all lifts and every translated Gram entry."""
    squares = {x*x % p for x in range(1, p)}
    t = next(x for x in range(1, p) if x not in squares)

    def mul(a, b):
        return ((a[0]*b[0] + t*a[1]*b[1]) % p, (a[1]*b[0] + a[0]*b[1]) % p)

    def representative(a):
        if a[1] == 0:
            return 1, 0
        return a[0]*pow(a[1], -1, p) % p, 1

    def sign(x):
        return 0 if x % p == 0 else (1 if x % p in squares else -1)

    def kernel(a, b):
        return sign(a[0]*b[1] - a[1]*b[0])

    orbit = [(1, 0)] + [(i, 1) for i in range(p)]
    for u in orbit:
        matrix = {}
        for a in orbit:
            raw = mul(u, a)
            norm = representative(raw)
            scale = raw[1] or raw[0]
            matrix[a] = norm, sign(scale)
        check(len({m[0] for m in matrix.values()}) == p+1, "orbit")
        det = sign(u[0]**2 - t*u[1]**2)
        for a, b in product(orbit, repeat=2):
            x, i = matrix[a]
            y, j = matrix[b]
            check(kernel(x, y) == det*i*j*kernel(a, b), "lift")
            columns = orbit[:min(5, p)]
            gram = sum(kernel(a, c)*kernel(b, c) for c in columns)
            moved = sum(kernel(x, matrix[c][0])*kernel(y, matrix[c][0]) for c in columns)
            check(moved == i*j*gram, "translated Gram")


if __name__ == "__main__":
    argparse.ArgumentParser(description=__doc__, allow_abbrev=False).parse_args()
    checked = 0
    for size in range(4, 15, 2):
        for tail in combinations(range(1, 14), size-1):
            support = (0,) + tail
            if tuple(tail[-1] - x for x in reversed(support)) != support:
                support_test(support)
                checked += 1
    print(f"{checked} asymmetric even supports passed both tests")
    primes = (5, 7, 11, 13, 17, 19, 23)
    for prime in primes:
        check_curves(prime)
        check_projective(prime)
    print(f"Gram and projective checks passed at {len(primes)} primes")
