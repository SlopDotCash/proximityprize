#!/usr/bin/env python3
"""Integer tests of odd projections and binary and quaternary Paley supports."""

import argparse

if __name__ == "__main__":
    argparse.ArgumentParser(description=__doc__, allow_abbrev=False).parse_args()

from itertools import combinations, product
from math import comb

from probe_paley_shift_multiplicities import require


def mask(items):
    return sum(1 << x for x in items)


def sites(p, word):
    return [i for i in range(p) if word >> i & 1]


def squares(p):
    return {x*x % p for x in range(1, p)}


def adjacency(p):
    Q = squares(p)
    return [mask((u+v) % p for v in Q) for u in range(p)]


def apply(cols, f):
    h = 0
    while f:
        bit = f & -f
        h ^= cols[bit.bit_length()-1]
        f ^= bit
    return h


def basis(vectors):
    pivots = {}
    for v in vectors:
        while v:
            index = v.bit_length()
            if index not in pivots:
                pivots[index] = v
                break
            v ^= pivots[index]
    return list(pivots.values())


def check_grid(p, grid):
    """Test odd fibers, then the specialized reversed polynomial at T=0."""
    D = p//2
    m, r = divmod(len(grid)-p, 2)
    require(m >= 0 and not r, ("size", p, grid))
    occupied = {u for u, _ in grid}
    require(len(occupied)+m > D, ("projection", p, grid))
    for t in set(range(1, p))-squares(p):
        counts = [0]*p
        for x, y in grid:
            counts[(x+t*y) % p] += 1
        require(all(c % 2 for c in counts), ("parity", p, t, grid))
    if m >= D-1:
        return 0
    shift = min(occupied)
    h = [1]+[0]*(D-1)
    for u in occupied:
        power = (D+1)*sum(x == u for x, y in grid)
        q = [comb(power, j)*pow(shift-u, j, p) % p for j in range(D)]
        h = [sum(h[j]*q[i-j] for j in range(i+1)) % p for i in range(D)]
    require(not any(h[m+1:]), ("coefficient gap", p, grid, h))
    return D-1-m


def equality_cases():
    """Check both binary codes, every odd projection and the mixed coefficients."""
    examples = {7: [1, 2, 4], 17: [0, 1, 4, 13, 16],
                31: [0, 1, 3, 5, 13, 15, 25],
                71: [0, 1, 5, 7, 23, 25, 33, 35, 44, 54, 57]}
    directions = 0
    for p, S in examples.items():
        s, h = len(S), p//2
        r = (s*s-p)//2
        require((s+1)**2 == 2*p+2 and s == len(set(S)), ("equality", p))
        word, ones = mask(S), (1 << p)-1
        image = apply(adjacency(p), word)
        require(image == (ones if h % 2 else 0) if p == 71 else
                image ^ word == (0 if h % 2 else ones), ("code", p))
        check_grid(p, list(product(S, repeat=2)))
        directions += p*h
        # Multiply the linear factors and take the unique square root degree by degree.
        n = 2*h
        F = [[0]*n for _ in range(n)]
        F[0][0] = 1
        for x, y in product(S, repeat=2):
            for d in range(n-1, 0, -1):
                for i in range(d+1):
                    j = d-i
                    F[i][j] = (F[i][j] - (x*F[i-1][j] if i else 0)
                               - (y*F[i][j-1] if j else 0)) % p
        C = [[0]*n for _ in range(n)]
        for d in range(1, n):
            for i in range(d+1):
                j = d-i
                lower = sum(C[a][b]*C[i-a][j-b] for a in range(i+1) for b in range(j+1))
                C[i][j] = (F[i][j]-lower)*(h+1) % p
                if i < h and j < h and d > r:
                    require(C[i][j] == 0, ("mixed gap", p, i, j))
        require(C[h][0] != 0, ("leading term", p))
        for k in range(h):
            require(C[h+k][0] == C[k][h] == C[h][k], ("ends", p, k))
    print(f"Equality witnesses at {list(examples)}, {directions} odd projection counts")


def split_products(p, distance):
    """Every root set with size strictly below the minimum distance."""
    A, ones = adjacency(p), (1 << p)-1
    count = 0
    for k in range(1, distance):
        for E in combinations(range(p), k):
            f = mask(E)
            outside = ones ^ f
            parity = (apply(A, f) & outside).bit_count()
            trace = abs(p-k-2*parity)
            require(trace <= p-2*distance-k % 2, ("trace", p, E, trace))
            count += 1
    print(f"p={p} split products={count}")


def binary(p):
    A = adjacency(p)
    one = (1 << p)-1
    const = one if (p//2) % 2 else 0
    G = basis([a ^ (1 << i) ^ const for i, a in enumerate(A)])
    require(len(G) == p//2+1, ("dimension", p))
    d = p+1
    minimum = []
    word = 0
    for i in range(1, 1 << len(G)):
        word ^= G[(i & -i).bit_length()-1]
        size = word.bit_count()
        require(apply(A, word) == (const if size % 2 else 0), ("word", p, word))
        require((size+1)**2 >= 2*p+2, ("distance", p, size))
        if size < d:
            d, minimum = size, []
        if size == d:
            minimum.append(word)
    require(d % 2 == 1, ("odd minimum", p))
    gap = 0
    for word in minimum:
        S = sites(p, word)
        gap += check_grid(p, list(product(S, repeat=2)))
    print(f"p={p} nonzero words={2**len(G)-1} d={d} minimum grids={len(minimum)} "
          f"zero coefficients={gap}")
    return d


def local(p):
    A = adjacency(p)
    best, minimizers = p, []
    for f in range(1, 1 << p):
        h = apply(A, f)
        w = (f | h).bit_count()
        require((w+1)*(w+2) >= 3*p+3, ("local bound", p, f))
        if w < best:
            best, minimizers = w, []
        if w == best:
            minimizers.append((f, h))
    grids = gap = 0
    for f, h in minimizers:
        # Colors 1, omega, omega^2 encoded by exponents 0,1,2.
        color = {t: ((f >> t) & 1) + 2*((h >> t) & 1) - 1 for t in sites(p, f|h)}
        require(f.bit_count() % 2 == 1 and h.bit_count() % 2 == 0, ("infinity", f, h))
        color[p] = 0
        for anchor in color:
            def chart(x):
                if anchor == p:
                    return x
                return 0 if x == p else -pow(x-anchor, -1, p) % p
            z = {chart(t): (c-color[anchor]) % 3 for t, c in color.items() if t != anchor}
            for beta in (1, 2):
                grid = [(x, y) for x in z for y in z if (z[x]+z[y]) % 3 != beta]
                gap += check_grid(p, grid)
                grids += 1
    print(f"p={p} local supports={2**p-1} minimum union={best} "
          f"colored grids={grids} zero coefficients={gap}")
    return best


def conjugate_grids(p, colors):
    """Use two different anchor colors without independently rescaling them."""
    def anchored(r):
        def move(x):
            if r == p:
                return x
            return 0 if x == p else pow((r-x) % p, -1, p)
        return [(move(x), c) for x, c in colors.items() if x != r]

    charts = {r: anchored(r) for r in colors}
    count = 0
    for a, b in product(colors, repeat=2):
        if colors[a] == colors[b]:
            continue
        grid = [(x, y) for x, i in charts[a] for y, j in charts[b] if i != j]
        occupied = {u for u, _ in grid}
        h = (len(grid)+2*len(occupied)-2*p-1)//2
        require(h >= 0, ("slack", p, a, b))
        for t in squares(p):
            parity = 0
            for x, y in grid:
                parity ^= 1 << ((x+t*y) % p)
            require(parity == (1 << p)-1, ("conjugate", p, a, b, t))
        if p > 3 and len(grid) < 2*p-1:
            means = {}
            for x in occupied:
                fiber = [v for u, v in grid if x == u]
                mu = sum(fiber)*pow(len(fiber), -1, p) % p
                means[mu] = means.get(mu, 0)+1
            require(sum(n > h for n in means.values()) <= 1, ("means", p, means, h))
        count += 1
    return count


def quaternary(p):
    """Enumerate all words with sum 0 or 1, covering the rest by scalar multiples."""
    A = adjacency(p)
    one = (1 << p)-1
    eps = (p//2) % 2
    best = p
    minimum = []
    for f in range(1, 1 << p):
        sigma = f.bit_count() % 2
        h = apply(A, f) ^ (one if eps and sigma else 0)
        weight = (f | h).bit_count()
        require(h.bit_count() % 2 == 0, ("sum", p, f))
        require(apply(A, h) == (f ^ h ^ (one if sigma else 0)), ("imaginary", p, f))
        require((weight+1)*(weight+2) >= 3*p+3, ("quaternary bound", p, f))
        if weight < best:
            best, minimum = weight, []
        if weight == best:
            minimum.append((f, h))
    require(((best+1)**2 < 3*(p+1)) == (p in (3, 5, 13)), ("exceptions", p, best))
    count = 0
    for f, h in minimum:
        require(f.bit_count() % 2 == 1, ("minimum sum", p))
        colors = {x: ((f >> x) & 1) + 2*((h >> x) & 1) for x in sites(p, f | h)}
        colors[p] = 1
        count += conjugate_grids(p, colors)
    print(f"p={p} quaternary representatives={2**p-1} d={best} minimum={len(minimum)} "
          f"conjugate grids={count}")


def small_point_sets():
    count = 0
    p = 3
    plane = list(product(range(p), repeat=2))
    for n in range(p, p*p+1):
        for grid in combinations(plane, n):
            a = len({u for u, _ in grid})
            if a == p or any(sum(u == i for u, _ in grid) == p for i in range(p)):
                continue
            for e in (1, 2):
                D = 0
                for t in range(p):
                    counts = [sum((u+t*v) % p == b for u, v in grid) for b in range(p)]
                    D += all(c and (c-1) % e == 0 for c in counts)
                require(not D or D < a+(n-p)//e, ("general grid", grid, e))
                count += 1
    print(f"{count} point-set tests")


if __name__ == "__main__":
    small_point_sets()
    equality_cases()
    for prime, distance in ((7, 3), (17, 5), (23, 7), (31, 7)):
        split_products(prime, distance)
    for prime, witness in ((7, [0, 1, 5]), (17, [0, 1, 4, 5, 11]),
                           (31, [0, 1, 2, 18, 21, 26, 27])):
        require(binary(prime) == len(witness), ("witness size", prime))
        require(apply(adjacency(prime), mask(witness)) ==
                ((1 << prime)-1 if prime % 4 == 3 else 0), ("witness", prime))
    require(binary(23) == 7, "Golay")
    require(local(5) == 3 and local(13) == 5, "local examples")
    for prime in (3, 5, 11, 13, 19):
        quaternary(prime)
