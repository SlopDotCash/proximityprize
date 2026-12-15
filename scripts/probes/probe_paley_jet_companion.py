#!/usr/bin/env python3
"""Compute the space of ordered biforms subject to the Paley contact polygons."""

import argparse

if __name__ == "__main__":
    argparse.ArgumentParser(description=__doc__, allow_abbrev=False).parse_args()

from itertools import combinations
from math import comb

from probe_paley_jet_area import field, polygon
from probe_paley_shift_multiplicities import require


def below(vertices):
    """The lattice points strictly below the compact convex boundary."""
    for (x, y), (u, v) in zip(vertices, vertices[1:]):
        for i in range(x, u):
            num = (u-i) * y + (i-x) * v
            for j in range((num + u - x - 1) // (u - x)):
                yield i, j


def add_row(p, pivots, row):
    """Sparse elimination over the prime field."""
    while row:
        i = min(row)
        k = row[i]
        if i not in pivots:
            inv = pow(k, -1, p)
            pivots[i] = {j: x*inv % p for j, x in row.items()}
            return
        for j, x in pivots[i].items():
            y = (row.get(j, 0) - k*x) % p
            if y:
                row[j] = y
            else:
                row.pop(j, None)


def nullity(p, A, L, omit=()):
    """Both orderings, with both F_p coordinates of every nonsplit constraint."""
    plus, mul, conj = field(p)
    infinity = p*p  # field elements have codes from zero through p^2-1
    roots = list(range(p)) + [infinity]
    pairs = list(combinations(roots, 2))
    pairs.extend((x, conj[x]) for x in range(p, p*p) if x < conj[x])
    pivots = {}
    N = L + 1
    powers = {}

    def basis(t, i):
        key = (t, i)
        if key not in powers:
            if t == infinity:
                powers[key] = {L-i: 1} if i <= L else {}
            else:
                r = {}
                z = 1
                for k in range(i, N):
                    x = mul[comb(k, i) % p][z]
                    if x:
                        r[k] = x
                    z = mul[z][t]
                powers[key] = r
        return powers[key]

    def at(t, u):
        return 1 if t == infinity else plus[t][-u % p]

    def sign(t, s, u):
        x = mul[at(t, u)][at(s, u)]
        require(x < p, ("not rational", p, t, s))
        return (pow(x, p // 2, p) + 1) % p - 1

    for t, s in pairs:
        if t in omit and s in omit:
            continue
        ns = p <= t < infinity
        a, b = (1, 1) if ns else (int(t in A), int(s in A))
        v = abs(sum(sign(t, s, u) for u in A))
        for i, j in below(polygon(v, a, b)):
            terms = [(k, l, mul[x][y]) for k, x in basis(t, i).items()
                     for l, y in basis(s, j).items()]
            for divisor in ((1, p) if ns else (1,)):
                add_row(p, pivots, {k*N+l: z//divisor % p for k, l, z in terms if z//divisor % p})
                add_row(p, pivots, {l*N+k: z//divisor % p for k, l, z in terms if z//divisor % p})
    return N*N - len(pivots)


def main():
    checked = trials = recovered = 0
    failures = []
    for p, A in [(5, (0, 1)), (7, (0, 1, 2, 3)), (11, (0, 1, 2, 4)),
                 (11, (0, 1, 2, 3, 5, 9)), (11, tuple(range(8))),
                 (13, (1, 4, 8, 10)), (13, (1, 2, 4, 6, 8, 11))]:
        h = len(A)//2
        M = h * (p//2 - h)
        for j in range(-1, h + 1):
            dim = nullity(p, A, M+j)
            expected = (j+1)**2
            require(dim == expected if j < h else dim > expected, (p, A, M, j, dim))
            checked += 1
        for B in combinations(sorted(set(range(p)) - set(A)), 2):
            trials += 1
            dim = nullity(p, A, M, B)
            require(dim >= 1, ("missing determinant", p, A, B))
            if dim != 1:
                failures.append((p, A, B, dim))
            recovered += int(dim == 1)
    require(failures == [(5, (0, 1), (2, 4), 2)], ("erasures", failures))
    print(f"Checked {checked} full contact spaces. Unique after {recovered}/{trials} "
          "two-label erasures in small fields (outside the sufficient range).")


if __name__ == "__main__":
    main()
