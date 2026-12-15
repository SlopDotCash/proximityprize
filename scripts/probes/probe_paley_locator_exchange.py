#!/usr/bin/env python3
"""Test full MCA label sets by interpolation and exchange laws by exact counting."""

import argparse

if __name__ == "__main__":
    argparse.ArgumentParser(description=__doc__, allow_abbrev=False).parse_args()

from collections import Counter, defaultdict
from itertools import combinations, product
from math import prod

from probe_paley_shift_multiplicities import require


def interpolation(p, grid, k):
    """All degree-below-k interpolations from k chosen coordinates, evaluated on grid."""
    for indices in combinations(range(len(grid)), k):
        nodes = [grid[i] for i in indices]
        coeff = [[prod((x-y)*pow(u-y, -1, p) for y in nodes if y != u) % p
                  for u in nodes] for x in grid]
        yield indices, coeff


def fold(p, basis, t, u, w):
    """Find the scalars with t hits by trying each possible interpolating subset."""
    found = set()
    for indices, coeff in basis:
        r = [(sum(a*u[i] for a, i in zip(row, indices))-x) % p for row, x in zip(coeff, u)]
        s = [(sum(a*w[i] for a, i in zip(row, indices))-x) % p for row, x in zip(coeff, w)]
        joint = sum(x == y == 0 for x, y in zip(r, s))
        require(joint < t, "simultaneous fit")
        labels = Counter(-x*pow(y, -1, p) % p for x, y in zip(r, s) if y)
        found.update(a for a, count in labels.items() if count+joint >= t)
    return found


def exchange(p, grid, z):
    """Count ordered blocks of four and eight, with replacement."""
    h = len(grid)
    blocks = Counter({(1, 1): 1})
    for _ in range(4):
        more = Counter()
        for (c, v), size in blocks.items():
            for x in grid:
                more[c*x % p, v*(z-x) % p] += size
        blocks = more
    ratio, eight = Counter(), Counter()
    for ((c, u), m), ((d, v), n) in product(blocks.items(), repeat=2):
        eight[c*d % p, u*v % p] += m*n
        if c == d:
            ratio[u*pow(v, -1, p) % p] += m*n
    require(sum(ratio.values()) == h**7, "exchange normalization")
    require(all(ratio[pow(x, -1, p)] == n for x, n in ratio.items()), "inversion")
    require(max(ratio.values()) == sum(n*n for n in blocks.values()), "diagonal atom")
    require(max(eight.values()) <= ratio[1], "eight-slot cap")
    # For each nonidentity ratio, compare the product collisions with the
    # average over pairs of scaled anchors in the disjoint coset zH.
    def collisions(a, b):
        weights = [(x-a)*pow(x-b, -1, p) % p for x in grid]
        counts = Counter(x*y % p for x, y in product(weights, repeat=2))
        return sum(n*n for n in counts.values())

    fixed = sum(collisions(z*pow(r, -1, p) % p, z) for r in grid if r != 1)
    scaled = sum(collisions(z*a % p, z*b % p) for a, b in product(grid, repeat=2) if a != b)
    require(scaled == h*fixed, "scaled anchor collisions")
    return ratio


def check(p, h, t):
    grid = tuple(x for x in range(1, p) if pow(x, h, p) == 1)
    require(len(grid) == h, "grid order")
    supports = defaultdict(list)
    for s in combinations(grid, t):
        supports[prod(s) % p].append(s)
    basis = list(interpolation(p, grid, t-2))
    cases, swaps = 0, 0
    for z in sorted(set(range(1, p))-set(grid)):
        inv = pow(z, -1, p)
        w = [pow(x-z, -1, p) for x in grid]
        law = exchange(p, grid, z)
        for c in grid:
            d = (-1)**t*c % p
            u = [(x**t+d)*pow(x, -1, p)*v % p for x, v in zip(grid, w)]
            values = {s: prod(z-x for x in s) % p for s in supports[c]}
            labels = {(v-z**t-d)*inv % p for v in values.values()}
            require(labels == fold(p, basis, t, u, w), "bad scalar set")
            cases += 1
            moves = Counter()
            for s, v in values.items():
                for other, b in values.items():
                    if len(set(s)-set(other)) == 4:
                        moves[s, b] += 24**2
                        swaps += 1
            for (s, b), count in moves.items():
                require(count <= law[b*pow(values[s], -1, p) % p], "exchange domination")
    print(f"p={p} h={h} t={t} classes={cases} valid support pairs={swaps}")
    return cases, swaps


def padded_example():
    p, pole = 97, 91
    low = {x for x in range(1, p) if pow(x, 16, p) == 1}
    top = {x for x in range(1, p) if pow(x, 32, p) == 1}
    require(70 in low and pole not in low and {x*x % p for x in top} == low, "projection")

    def folded(y):
        return (y**3+27+14*y)*pow(y*(y-pole), -1, p) % p

    require(len({folded(y) for y in low}) == 16, "no quotient fit")
    hits = {x for x in top if ((x+1)*folded(x*x)-16+4*x) % p == 0}
    require(hits == {1, 12, 18, 19, 27, 47, 69}, "lifted fit")


if __name__ == "__main__":
    padded_example()
    total = [check(*case) for case in [(11, 5, 3), (13, 6, 4), (17, 8, 3), (17, 8, 4),
                                       (17, 8, 5), (31, 10, 4), (41, 8, 4), (37, 12, 5)]]
    require(sum(y for _, y in total) > 0, "no valid exchange exercised")
    h0 = 2**30
    cap = 256*68**2
    require((27*48+32*64*(1+3*19))*h0 <= 27*67**2*(h0-1), "collision constant")
    require((h0*(h0-2)+cap-1)//cap == 973961855317 > 2**31, "eight slots")
    require(100*1024**8 <= 101*1023**8, "near constant")
    require((101*68**2+100)*h0 <= 100*4700*(h0-2), "mass cap")
    require((h0**2+4699)//4700 == 245302447788691, "benchmark")
    print("verified", sum(x for x, _ in total), "full scalar sets")
