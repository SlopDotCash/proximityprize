#!/usr/bin/env python3
"""Check paired involutions, their kernels and the map from a pair of images."""

import argparse

if __name__ == "__main__":
    argparse.ArgumentParser(description=__doc__, allow_abbrev=False).parse_args()

from collections import Counter
from itertools import combinations, permutations, product

from probe_paley_shift_multiplicities import require


def canonical(p, a, b, c):
    scale = pow(next(i for i in (a, b, c) if i % p), -1, p)
    return tuple(x*scale % p for x in (a, b, c))


def image(p, h, x):
    a, b, c = h
    u, v = (a, c) if x is None else (a*x+b, c*x-a)
    return u*pow(v, -1, p) % p if v % p else None


def character(p, t):
    v = pow(t, (p-1)//2, p)
    return -1 if v == p-1 else v


def all_maps(p):
    maps = {canonical(p, a, b, c) for a, b, c in product(range(p), repeat=3)
            if (a*a+b*c) % p}
    require(len(maps) == p*p, "size of nonsingular trace-zero locus")
    line = [None, *range(p)]
    for h in maps:
        a, b, c = h
        require(all(image(p, h, image(p, h, x)) == x for x in line), "involution")
        fixed = sum(image(p, h, x) == x for x in line)
        require(fixed == 1+character(p, a*a+b*c), "determinant and fixed points")
        for x, y in product(range(p), repeat=2):
            val = c*x*y-a*(x+y)-b
            require((val % p == 0) == (image(p, h, x) == y), "pair line")
    for x, y in combinations(line, 2):
        hits = Counter((image(p, h, x), image(p, h, y)) for h in maps)
        require(hits.pop((y, x)) == p-1, "swapping pencil")
        require(max(hits.values()) == 1, "non-swapped images determine map")
    return maps


def sample(p, maps, X, Y):
    draws = Counter()
    for x, y in permutations(X, 2):
        for z, w in product(Y, repeat=2):
            c = z+w-x-y
            a = z*w-x*y
            b = c*x*y-a*(x+y)
            det = (z-x)*(z-y)*(w-x)*(w-y)
            require(a*a+b*c == det, "integer determinant")
            h = canonical(p, a, b, c)
            require(h in maps, "membership")
            require(image(p, h, x) == y and image(p, h, z) == w, "exchange")
            draws[h] += 1
    budget = 0
    for h, count in draws.items():
        left = sum(image(p, h, x) in X-{x} for x in X)
        right = sum(image(p, h, z) in Y for z in Y)
        require(left*right == count, "ordered multiplicity")
        k = left//2+sum(image(p, h, z) in Y and z <= image(p, h, z) for z in Y)
        require(count <= k*k, "occupancy")
        budget += k**3
    cumulative = 0
    for r, total in enumerate(sorted(draws.values(), reverse=True), 1):
        require(total > 0, "positive draw count")
        cumulative += total
        require(cumulative**3 <= r*budget**2, "exceptional set")
    print(f"p={p} maps={len(maps)} draws={sum(draws.values())} support={len(draws)}")


if __name__ == "__main__":
    for prime, n in [(7, 2), (13, 3), (17, 4), (29, 5)]:
        sample(prime, all_maps(prime), set(range(n)), set(range(n, 2*n)))
