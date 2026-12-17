#!/usr/bin/env python3
"""Check affine replication and the second moments of ordered image pairs."""

import argparse

if __name__ == "__main__":
    argparse.ArgumentParser(description=__doc__, allow_abbrev=False).parse_args()

from collections import Counter
from itertools import combinations, permutations, product

from probe_paley_shift_multiplicities import require


def energy(S, p):
    return sum(v*v for v in Counter((x-y) % p for x in S for y in S).values())


def check(p, A, B, I, D, E):
    X = {(a-d*i) % p for a, d, i in product(A, D, I)}
    Y = {(b-e*i) % p for b, e, i in product(B, E, I)}
    squares = {i*i % p for i in range(1, p)}

    def chi(x):
        return (1 if x % p in squares else -1) if x % p else 0

    # These weights include zero and both signs and are extended by zero.
    f = {x: (7*x+1) % 5-2 for x in A}
    h = {y: (3*y+2) % 7-3 for y in B}
    base = sum(f[a]*h[b]*chi(a-b) for a, b in product(A, B))

    def affine_counts(U, c):
        return Counter((x-c*y) % p for x in U for y in U)

    full = Counter()
    distinct = Counter()
    for d in D:
        inv = pow(d, -1, p)
        for i in I:
            replicated = sum(f.get((x+d*i) % p, 0)*h[b]*chi(d)*chi(i-(b-x)*inv)
                             for x, b in product(X, B))
            require(replicated == base, ("one side", p, d, i))
        for x in X:
            image = [(b-x)*inv % p for b in B]
            full.update(product(image, repeat=2))
            distinct.update(permutations(image, 2))

    gamma = gamma_off = mixed = 0
    for c in range(1, p):
        d_c = sum(c*d % p in D for d in D)
        rx, rb = affine_counts(X, c), affine_counts(B, c)
        gamma += d_c*sum(rx[t]*v*v for t, v in rb.items())
        gamma_off += d_c*sum(rx[t]*v*(v-1) for t, v in rb.items())
        mixed += d_c*max(rx.values(), default=0)
        require(sum(v*v for v in rb.values()) <= energy(B, p), ("mixed energy", p, c))
    require(gamma == sum(v*v for v in full.values()), ("total", p))
    require(gamma_off == sum(v*v for v in distinct.values()), ("off diagonal", p))
    require(gamma <= mixed*energy(B, p), ("energy budget", p))

    # Two independent steps. Count the relative slope and intercept in two ways.
    W = Counter()
    s = Counter((y-x) % p for x, y in product(X, Y))
    for d, e in product(D, E):
        inv = pow(d, -1, p)
        for x, y in product(X, Y):
            W[e*inv % p, (y-x)*inv % p] += 1
        for i, j in product(I, I):
            replicated = sum(f.get((x+d*i) % p, 0)*h.get((y+e*j) % p, 0)*chi(d) *
                             chi(i-(y-x+e*j)*inv) for x, y in product(X, Y))
            require(replicated == base, ("both sides", p, d, e, i, j))
    require(sum(W.values()) == len(X)*len(Y)*len(D)*len(E), "total copies")
    for c in range(1, p):
        for b in range(p):
            require(W[c, b] == sum(s[d*b % p] for d in D if c*d % p in E),
                    ("multiplicity", p, c, b))
    # A permutation of the ordered distinct pairs for each ordered pair i,j.
    for i, j in permutations(I, 2):
        pairs = {((c*i+b) % p, (c*j+b) % p) for c in range(1, p) for b in range(p)}
        require(len(pairs) == p*(p-1), ("pair orbit", p, i, j))
    return gamma, gamma_off


if __name__ == "__main__":
    for left, right in ((set(), {0, 1}), ({0, 1}, set()), (set(), set())):
        require(check(5, left, right, (0, 1), {1}, {2}) == (0, 0), "empty")
    for prime in (5, 7, 11, 13):
        cases = total = off = 0
        for partner in combinations(range(prime), 3):
            u, v = check(prime, {0, 1, 3}, set(partner), (0, 1), {1, 2}, {1, prime-1})
            cases += 1
            total += u
            off += v
        print(f"p={prime} partners={cases} total={total} off-diagonal={off}")
    for prime in (31, 101):
        print(prime, check(prime, {0, 1, 3, 4, 6, 7}, {0, 3, 5, 7, 11, 13},
                           (0, 1, 2), {1, 3, 4}, {1, 2, 5}))
