#!/usr/bin/env python3
"""Exhaust the mixed (k+1)-sets for the two-arc secant obstruction."""

import argparse

if __name__ == "__main__":
    argparse.ArgumentParser(description=__doc__, allow_abbrev=False).parse_args()

from itertools import combinations
from math import comb, prod

from probe_mca_secant_list import grid


def check(p, n, k):
    xs = grid(p, n)
    s = k - 2
    h = (n - s) // 2
    assert s + 2 * h == n and h >= 2
    a, b = range(s, s + h), range(s + h, n)
    g = [prod(x - c for c in xs[:s]) % p for x in xs]
    v = [0 if i < s + h else y for i, y in enumerate(g)]
    u = [x * y % p for x, y in zip(xs, v)]
    for i in (*a, *b):
        z = -xs[i]
        f = [(x + z) * y % p if i in a else 0 for x, y in zip(xs, g)]
        hits = [j for j in range(n) if (u[j] + z * v[j] - f[j]) % p == 0]
        assert len(hits) == s + h + 1 and any(j in a for j in hits) and any(j in b for j in hits)
    inv = [[pow(x - y, -1, p) if x != y else 1 for y in xs] for x in xs]
    count = mixed = 0
    for sites in combinations(range(n), k + 1):
        # Leading terms of both degree <= k interpolation polynomials.
        weights = [prod(inv[i][j] for j in sites) % p for i in sites]
        fits = all(sum(w * row[i] for i, w in zip(sites, weights)) % p == 0 for row in (u, v))
        if fits:
            count += 1
            if any(i in a for i in sites) and any(i in b for i in sites):
                mixed += 1
    assert count == 2 * comb(s + h, k + 1) + mixed
    print(f'p={p}, n={n}, k={k}, checked={comb(n, k+1)}, extra mixed sets={mixed}')
    return mixed


if __name__ == '__main__':
    if not __debug__:
        raise SystemExit('Run with assertions enabled')
    for n, k in [(16, 8), (16, 4), (16, 2), (32, 4), (32, 2)]:
        assert check(65537, n, k) == 0
    assert check(17, 16, 8) == 20
    assert check(193, 16, 8) == 2
