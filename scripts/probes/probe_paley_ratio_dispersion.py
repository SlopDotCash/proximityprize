"""Finite checks of the ratio collision and rational transport identities."""

import argparse

if __name__ == "__main__":
    argparse.ArgumentParser(description=__doc__, allow_abbrev=False).parse_args()

from collections import Counter
from itertools import combinations, permutations, product
from math import isqrt

if not __debug__:
    raise RuntimeError("Run with assertions enabled")


def run(p):
    def div(a, b):
        return a * pow(b, -1, p) % p

    def chi(x):
        a = pow(x % p, (p - 1) // 2, p)
        return a if a in (0, 1) else -1

    sites = range(p)
    q4 = 0
    for a, c, e, d in permutations(sites, 4):
        den0 = (e + d - a - c) % p
        if den0:
            y = div(e * d - a * c, den0)
            assert (den0 * (y - a) - (e - a) * (d - a)) % p == 0
            assert (den0 * (y - c) - (e - c) * (d - c)) % p == 0
            assert (den0 * (y - e) + (e - a) * (e - c)) % p == 0
            assert (den0 * (y - d) + (d - a) * (d - c)) % p == 0
            assert chi((y - a) * (y - c)) == chi((e - a) * (d - a) * (e - c) * (d - c))
        b = div(e - a, e - c)
        lam = div(b * (d - c), d - a)
        den = 4 * b * (b - 1) * (b - lam) % p
        u = div((b * b - lam) ** 2, den)
        assert (u - 1) % p == div((b * b - 2 * b + lam) ** 2, den)
        assert (u - lam) % p == div((b * b - 2 * lam * b + lam) ** 2, den)
        if u in (0, 1, b, lam):
            continue
        f = div(u * a - b * c, u - b)
        assert len({f, a, c, e, d}) == 5
        for x in (c, e, d):
            assert chi((f - x) * (f - a)) == chi(den * b * (c - a) * (x - a))
        q4 += 1
    tested = 0
    n = max(3, isqrt(p))
    for U in combinations(sites, n):
        if U[0] != 0:
            break
        R = Counter()
        D = 0
        for x, y, z in permutations(U, 3):
            R[div(x - y, x - z)] += 1
            C = sum(chi((w - x) * (w - y) * (w - z)) for w in sites)
            r = (p - 3 + C) % 8
            D += 2 * (r == 4) - 1 if p % 4 == 1 else 1 - 4 * (r == 0)
        if p % 4 == 3:
            assert D == 3 * sum(k * chi(l) for l, k in R.items())
        K = [
            sum((a * x + b) % p in U for x in U) for a, b in product(range(1, p), sites)
        ]
        assert sum(k * k for k in R.values()) == sum(k * (k - 1) * (k - 2) for k in K)
        W = set(sites) - set(U)
        M = Counter(div(w - x, z - x) for x, z in permutations(U, 2) for w in W)
        L = [
            sum((a * x + b) % p in W for x in W) for a, b in product(range(1, p), sites)
        ]
        assert sum(k * k for k in M.values()) == sum(
            k * (k - 1) * l for k, l in zip(K, L)
        )
        tested += 1
        if tested == 30:
            break
    print(p, q4, tested)


for p in [7, 11, 13, 17, 19, 23]:
    run(p)
