#!/usr/bin/env python3
"""Check mixed differences and moving common powers, including wrapped boxes."""

import argparse

if __name__ == "__main__":
    argparse.ArgumentParser(description=__doc__, allow_abbrev=False).parse_args()

from itertools import product
from math import prod

from probe_paley_shift_multiplicities import require


def mixed(p, b, c, f):
    g = range(p)
    rb, rc = [[sum(a[x]*a[(x+z) % p] for x in g) for z in g] for a in (b, c)]
    # The target f is an indicator. The two source weights can be nonbinary.
    columns = [sum(b[x]*f[(x-y) % p] for x in g) for y in g]
    mass = sum(c[y]*columns[y] for y in g)
    m = [[sum(f[u]*c[(x-u) % p]*b[(w+x-u) % p] for u in g) for w in g] for x in g]
    pairs = [(x, y) for x, y in product(g, repeat=2)]
    require(sum(b[x]*f[w]*m[x][w] for x, w in pairs) ==
            sum(c[y]*columns[y]**2 for y in g), "column identity")
    t = {(u, v): sum(b[x]*c[(x-u) % p]*c[(x-v) % p] for x in g) for u, v in pairs}
    require(sum(b[x]*m[x][w]**2 for x, w in pairs) ==
            sum(f[u]*f[v]*t[u, v]*rb[(u-v) % p] for u, v in pairs), "row identity")
    q = sum(rb[z]*rc[z]**2 for z in g)
    require(sum(w*w for w in t.values()) == q, "mixed cubic moment")
    e = sum(f[u]*f[v]*rb[(u-v) % p]**2 for u, v in pairs)
    require(mass**8 <= sum(c)**4*(sum(b)*sum(f))**2*q*e, "mixed trace")


def plus(a, b):
    return tuple(x+y for x, y in zip(a, b, strict=True))


def shifted(p, g, h, dims, lengths):
    def powers(base, indices):
        return prod(pow(x, i, p) for x, i in zip(base, indices, strict=True)) % p

    def box(lengths, expansion):
        return list(product(*(range(-expansion*(n-1), expansion*(n-1)+1) if expansion
                              else range(n) for n in lengths)))

    def chi(x):
        val = pow(x, (p-1)//2, p)
        return -1 if val == p-1 else val

    def phase(i, j):
        return (-1)**((sum(i)+sum(j)) % 2)

    a, b = box(dims, 0), box(lengths, 0)
    require(len({powers(g, i) for i in a}) == len(a), "first box")
    require(len({powers(h, j) for j in b}) == len(b), "second box")
    u = {powers(g, i): i for i in box(dims, 2)}
    v = {powers(h, j): j for j in box(lengths, 4)}
    common = u.keys() & v.keys()
    for s in range(1, p):
        left = sum(phase(i, j)*chi(powers(g, i)-powers(h, j)-s) for i, j in product(a, b))
        for q in common:
            right = sum(phase(i, j)*chi(powers(g, i)-powers(h, j)-s*q)
                        for i in (plus(k, u[q]) for k in a)
                        for j in (plus(l, v[q]) for l in b))
            require(left == right*phase(u[q], v[q])*chi(q), "moving shift")
    return (p-1)*len(common)


if __name__ == "__main__":
    count = 0
    for prime in (3, 5, 7, 11, 13, 17, 19):
        for seed in range(18):
            vals = range(prime)
            mixed(prime, [(i**2+seed) % 4 for i in vals], [(i**3+seed*i) % 5 for i in vals],
                  [int((i+seed) % 7 < seed % 7) for i in vals])
            count += 1
    print("mixed trace tests", count)
    print("box shifts", sum(shifted(*data) for data in [
        (17, (3,), (5,), (11,), (9,)),
        (31, (3, 27), (7, 18), (3, 4), (2, 3)),
        (41, (6, 36), (3, 9), (2, 5), (2, 3)),
        (43, (3, 9, 38), (5,), (2, 2, 2), (11,)),
    ]))
