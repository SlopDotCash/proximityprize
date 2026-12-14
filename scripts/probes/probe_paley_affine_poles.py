#!/usr/bin/env python3
"""Exact affine pullback, two-image multiplicity and incidence walk checks."""

import argparse

if __name__ == "__main__":
    argparse.ArgumentParser(description=__doc__, allow_abbrev=False).parse_args()

from collections import Counter, defaultdict
from itertools import combinations, product

from probe_paley_involution_poles import signed_max
from probe_paley_shift_multiplicities import require


def normalize(matrix, p):
    scale = pow(next(a for a in matrix if a % p), -1, p)
    return tuple(x * scale % p for x in matrix)


def action(matrix, y, p):
    a, b, c, d = matrix
    u, v = (a, c) if y == p else (a*y+b, c*y+d)
    return u*pow(v, -1, p) % p if v % p else p


def powers(M):
    return [[sum(x*y for x, y in zip(row, col)) for col in zip(*M)] for row in M]


def pair(A, B):
    return sum(x*y for u, v in zip(A, B) for x, y in zip(u, v))


def walk(p, q, maps, sign):
    # Work before division by nD. Include the point at infinity in Y.
    X = list(range(0, p, 2))
    Y = list(range(1, p, 2)) + [p]
    m, n = len(X), len(Y)
    selected = [f for f in maps if f[0] % 3]
    if not selected:
        return
    degrees = Counter(f[y] for f in selected for y in Y)
    labels = [z for z in degrees if degrees[z].bit_length() == max(degrees.values()).bit_length()]
    D = max(degrees.values())
    M = [[0]*len(labels) for _ in labels]
    for f in selected:
        U = {f[y] for y in Y}
        for i, z in enumerate(labels):
            for j, w in enumerate(labels):
                if z in U and w in U and i != j and not (q == 0 and f[z] == w):
                    M[i][j] += 1
    require(all(sum(row) <= n*D and max(row) <= 2*n*n for row in M), ("walk", p, q))
    require(M == [list(col) for col in zip(*M)], ("symmetry", p, q))
    cols = [[1 if z == p else sign(x-z) for x in X] for z in labels]
    A = [[sum(x*y for x, y in zip(v, w))**4 for v in cols] for w in cols]
    tr = sum(row[i] for i, row in enumerate(A))
    N = len(labels)*m**4
    require(tr <= N, ("trace", p, q))
    initial = pair(A, M)
    for h in range(4):
        j = 2**h
        require(initial**(2*j) <= N**(2*j-2)*pair(A, A)*pair(M, M), ("return", p, q, j))
        M2 = powers(M)
        require(pair(A, M)**2 <= tr*pair(A, M2), ("doubling", p, q, j))
        M = M2


def check(p):
    squares = {i*i % p for i in range(1, p)}

    def sign(z):
        return (1 if z % p in squares else -1) if z % p else 0

    # Enumerate PGL by first nonzero bottom-row entry, not by conjugacy class.
    families = defaultdict(dict)
    for (c, d), a, b in product([(1, d) for d in range(p)] + [(0, 1)], range(p), range(p)):
        det = (a*d-b*c) % p
        if not det:
            continue
        q = (a+d)**2 * pow(det, -1, p) % p
        T = normalize((a, b, c, d), p)
        f = tuple(action(T, i, p) for i in range(p+1))
        require(len(set(f)) == p+1, ("permutation", T))
        families[q][T] = f
    require(sum(map(len, families.values())) == p**3-p, ("size", p))
    for q, group in families.items():
        for y, z in combinations(range(p+1), 2):
            counts = Counter((f[y], f[z]) for f in group.values())
            for target, count in counts.items():
                if q == 0 and target == (z, y):
                    require(count == p-1, ("swap", p, y, z))
                else:
                    require(count <= 2, ("pair", p, q, target, count))
        walk(p, q, group.values(), sign)

    X = sorted({0, 1, 3, 4, 7} & set(range(p)))
    Y = sorted({1, 2, 3, 5, 8} & set(range(p)))
    identity = (1, 0, 0, 1)
    checked = 0
    for l in range(1, p):
        q = (1+l)**2 * pow(l, -1, p) % p
        hits = Counter()
        for r, s in product(range(p), repeat=2):
            a, b, c, d = 1+r*s, r*(l-1-r*s), s, l-r*s
            T = normalize((a, b, c, d), p)
            require(families[q][T][r] == r, ("fixed", p, l, r, s))
            require((T == identity) == (l == 1 and s == 0), ("identity", p, l, r, s))
            hits[T] += 1
            U, V = [x for x in X if x != r], [y for y in Y if y != r]
            M = [[sign(pow(x-r, -1, p)-l*pow(y-r, -1, p)-s) for y in V] for x in U]
            R = [[sign(x*(c*y+d)-(a*y+b)) for y in V] for x in U]
            require(all(R[i][j] == M[i][j]*sign(-(x-r)*(y-r))
                        for i, x in enumerate(U) for j, y in enumerate(V)),
                    ("kernel", p, l, r, s))
            if p <= 7:
                require(signed_max(M) == signed_max(R), ("signs", p, l, r, s))
            checked += 1
        require(hits.pop(identity, 0) == (p if l == 1 else 0), ("identity count", p, l))
        require(max(hits.values()) <= (2 if l == p-1 else 1), ("recover", p, l))

    # The second application uses all translated reciprocal maps at a fixed c.
    reciprocal = [tuple(action((u, 1-u*v, 1, -v), i, p) for i in range(p+1))
                  for u, v in product(range(p), repeat=2)]
    for y, z in combinations(range(p+1), 2):
        counts = Counter((f[y], f[z]) for f in reciprocal)
        require(max(counts.values()) <= 2, ("reciprocal", p, y, z))
    walk(p, None, reciprocal, sign)
    print(f"p={p} projectivities={p**3-p} pullbacks={checked} walks={len(families)+1}")


if __name__ == "__main__":
    for prime in (3, 5, 7, 11, 13, 17, 23):
        check(prime)
