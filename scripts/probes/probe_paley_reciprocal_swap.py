#!/usr/bin/env python3
"""Test reciprocal swaps, exceptional branches, and a four-site counterexample."""

from collections import Counter, defaultdict
from itertools import product
from math import prod

from probe_paley_shift_multiplicities import require


def chi(x, p):
    r = pow(x, (p-1)//2, p)
    return -1 if r == p-1 else r


def check(p):
    units = range(1, p)
    inv = {x: pow(x, -1, p) for x in units}
    b = {y*y % p for y in units}
    f = {z: sum(chi(z-y, p) for y in b) for z in range(p)}
    require(sum(v*v for v in f.values()) == len(b)*(p-len(b)), "complete moment")
    # Collect every nonzero multiplier by its center, including center zero.
    groups = defaultdict(list)
    for x, r in product(units, repeat=2):
        t = x*(r-inv[r]) % p
        groups[t].append((x, r))
    hist = Counter()
    for t in range(p):
        rows = Counter(x for x, _ in groups[t])
        require(all(rows[x] == 1+chi(t*t+4*x*x, p) for x in units), "lift count")
        for (x, r), (w, s) in product(groups[t], repeat=2):
            z = x*s*inv[r] % p
            require(s*(x*r-t) % p == z, "linear identity")
            require(((x*x-w*z)*s*s-z*(z-w)) % p == 0, "elimination")
            hist[x, w, z] += 1
    for x, w in product(units, repeat=2):
        pinned = p-1 if (x*x-w*w) % p == 0 else 0
        require(hist[x, w, w] == pinned, "all pinned lifts")
        require(all(hist[x, w, z] <= 2 for z in units if z != w), "two choices")
        err = sum(hist[x, w, z]*f[z]**2 for z in units)-pinned*f[w]**2
        require(0 <= err <= 2*len(b)*(p-len(b)), "unpinned contribution")
    print("prime", p, "anchor pairs", (p-1)**2, "lifts", sum(hist.values()))


def counterexample():
    p, z, t = 43, 2, 27
    h = {x*x % p for x in range(1, p)}
    rows = [(18, 21, (6, 36), (1, 24)),
            (24, 9, (10, 13), (15, 36)),
            (33, 4, (14, 40), (16, 23))]
    columns = {8: (1, 35), 23: (9, 23)}
    q = (4, 11)

    def label(s, c):
        require(len(set(s)) == 4 and set(s) <= h and prod(s) % p == c, "support")
        return prod(z-x for x in s) % p

    u, v = [], []
    for x, r, block, residual in rows:
        inv = pow(r, -1, p)
        require(chi(r, p) == 1 and x*(r-inv) % p == t, "square lift")
        require(prod(block) % p == prod(q) % p == 1, "same block product")
        require(label(residual+block, 24) == x, "row before swap")
        require(label(residual+q, 24) == x*r % p, "row after swap")
        u.append(x*r % p)
        for y, rest in columns.items():
            require(label(rest+q, 35) == y, "column before swap")
            require(label(rest+block, 35) == y*inv % p, "column after swap")
            v.append((t+y*inv) % p)
            require(chi(x-y, p) == chi(u[-1]-v[-1], p) == 1, "coupled signs")
    matrix = [[chi(a-b, p) for b in v] for a in u]
    require(sum(map(sum, matrix)) == 0, "independent mean")
    for i, j in product(range(3), repeat=2):
        gram = sum(a*b for a, b in zip(matrix[i], matrix[j]))
        require(gram == 8*(i == j)-2, "Gram matrix")
    print("u", u, "v", v, "matrix", matrix)


if __name__ == "__main__":
    counterexample()
    for prime in (3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53):
        check(prime)
