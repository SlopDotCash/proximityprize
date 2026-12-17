#!/usr/bin/env python3
"""Exact construction checks for padded-deep-mca.md, without third-party packages."""

import argparse

if __name__ == "__main__":
    argparse.ArgumentParser(description=__doc__).parse_args()

from functools import lru_cache
from itertools import combinations
from math import comb, prod

BLS = 52435875175126190479447740508185965837690552500527637822603658699938581184513


def check(condition, detail):
    if not condition:
        raise ArithmeticError(detail)


@lru_cache(None)
def window(d, v, count):
    """Mirror the five-size window on the children, including both orientations."""
    if d == 0:
        return comb(2, v) if count == v and v <= 2 else 0
    total = 0
    for occ in range(min(2, v) + 1):
        b = max(0, (v - occ) * (2**d - 1) // d - 2)
        for i in range(b, b + 5):
            j = count - occ - i
            if b <= j < b + 5:
                total += comb(2, occ) * window(d - 1, v - occ, i) * window(d - 1, v - occ, j)
    return total


def production():
    check(window(6, 7, 129) == 2855928204958610272006455846553625806503936, "window reference")
    for h, j, t, ceiling, bits in (
        (256, 128, 131, 520093697, 125),
        (256, 64, 66, 792723457, 58),
        (256, 32, 34, 926941185, 124),
        (512, 32, 34, 1000341505, 89),
    ):
        count = window(6, 7, 130) if j == 128 else comb(h, t)
        m = 2**30 // h
        check(count > h * 2**131, "source class too small")
        check((2**131 + 1) * (h - t) > h * 2**129, "missing-fiber loss")
        check((h - t - 1) * m + 1 == ceiling, "error count")
        source_floor = (count - 1) // h
        if j == 128:
            check(source_floor == 6333192075776136440857107281427975634943, "half-rate window")
        check(h * source_floor < count, "strict list bound")
        cap = 2**(256 - bits)
        check(h * (cap + cap // 8) < (source_floor + 1) * (h - t), "density retention")
        check(2**bits >= 4096 >= h + 24 * j, "collision coefficient")
        for q in (h + 1, 2**128 - 1, 2**128, BLS, 2**256 - 1):
            budget = q // 2**128
            check(j * comb(2 * budget + 1, 2) < (q - h) * (budget + 1), "evaluation loss")
            b = q // 2**bits
            retained = b + b // 8 + 1
            check(j * comb(retained, 2) < (q - h) * (retained - b), "density collisions")
            check(q < (b + 1) * 2**bits, "strict density")
        print(f"1/{h//j}  pre-bucket count {count}  failure at {ceiling:,}  density > 2^-{bits}")


def evaluate(coeff, x, p):
    return sum(c * pow(x, i, p) for i, c in enumerate(coeff)) % p


def locator(roots, p):
    coeff = [1]
    for r in roots:
        coeff = [(a - r * b) % p for a, b in zip([0] + coeff, coeff + [0])]
    return coeff


def fit(points, values, x, p):
    """Interpolate directly, independently of the polynomial construction."""
    total = 0
    for a, val in zip(points, values):
        rest = [b for b in points if b != a]
        total += val * prod(x - b for b in rest) * pow(prod(a - b for b in rest), -1, p)
    return total % p


def test_grid(p, shift, m=4):
    h, j, t = 8, 2, 4
    n, k = h * m, j * m
    g = next(w for a in range(2, p) if pow(w := pow(a, (p-1)//n, p), n//2, p) == p-1)
    grid = [shift * pow(g, i, p) % p for i in range(n)]
    labels = [pow(x, m, p) for x in grid]
    base = sorted(set(labels))
    check(len(base) == h and all(labels.count(y) == m for y in base), "power fibers")
    buckets = {}
    for support in combinations(base, t):
        loc = locator(support, p)
        buckets.setdefault(loc[0], []).append((support, [(-c) % p for c in loc[1:-1]]))
    c, family = max(buckets.items(), key=lambda item: len(item[1]))
    center = {y: (pow(y, t, p) + c) * pow(y, -1, p) % p for y in base}
    a = max(base, key=lambda y: sum(y not in s for s, _ in family))
    keep = [(s, f) for s, f in family if a not in s]
    check(h * len(keep) >= len(family) * (h - t), "averaging")
    zeros = [x for x, y in zip(grid, labels) if y == a][:-1]
    poles = [z for z in range(min(p, 64)) if z not in base]
    z = max(poles, key=lambda z: len({evaluate(f, z, p) for _, f in keep}))
    direction = {x: prod(x-r for r in zeros) * pow(y-z, -1, p) % p for x, y in zip(grid, labels)}
    row = {x: direction[x] * center[y] % p for x, y in zip(grid, labels)}
    scalars = set()
    for s, f in keep:
        scalar = -evaluate(f, z, p) % p
        scalars.add(scalar)
        sites = [x for x, y in zip(grid, labels) if y in s or x in zeros]
        check(len(sites) == (t+1)*m-1, "marked site count")
        folded = [(row[x] + scalar * direction[x]) % p for x in sites]
        check(all(fit(sites[:k], folded[:k], x, p) == y for x, y in zip(sites, folded)), "fold")
        check(any(fit(sites[:k], [direction[b] for b in sites[:k]], x, p) != direction[x]
                  for x in sites[k:]), "joint support incorrectly explained")
    check(len(scalars) >= 4, "label loss")
    print(f"p={p} shift={shift}  {len(scalars)} bad scalars at {n - len(sites)} errors")
    # Full-rank differences in the unpunctured polynomial family rule out any
    # simultaneous two-point affine evaluation relation at distinct poles.
    if p == 97 and shift == 1:
        polys = [f for _, f in family]
        rows = [[(a-b) % p for a, b in zip(f, polys[0])] for f in polys[1:]]
        for u, v, w in combinations(rows, 3):
            det = sum(u[i] * (v[(i+1)%3]*w[(i+2)%3]-v[(i+2)%3]*w[(i+1)%3]) for i in range(3))
            if det % p:
                print("two-pole obstruction", c, polys[0], u, v, w, "det", det % p)
                break
        else:
            raise ArithmeticError("missing rank-three obstruction")


if __name__ == "__main__":
    production()
    for prime in (97, 193, 65537, BLS):
        for scale in (1, 3):
            test_grid(prime, scale)
