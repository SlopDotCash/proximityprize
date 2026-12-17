"""Check rational labels by CRT and integer valuations without complex rounding."""

import argparse
from itertools import combinations, permutations, product
from math import isqrt


def run(n):
    assert n >= 4 and n % 2 == 0
    labels = list(range(1, 2 * n + 1))
    A, C = labels[:n], labels[n:]
    if n == 4:
        A, C = [1, 2, 5, 6], [3, 4, 7, 8]
    side = {i: k < n // 2 for part in (A, C) for k, i in enumerate(part)}
    primes = {}
    p = 2 * n
    x = {i: 0 for i in labels}
    modulus = 1
    for a, b in combinations(labels, 2):
        if side[a] != side[b]:
            continue
        p += 1
        while any(p % t == 0 for t in range(2, isqrt(p) + 1)):
            p += 1
        primes[a, b] = p
        m = p * p
        for i in labels:
            residue = 0 if i == a else p if i == b else i
            x[i] += modulus * (((residue - x[i]) * pow(modulus, -1, m)) % m)
        modulus *= m
    assert len(set(x.values())) == 2 * n and min(x.values()) > 0
    M = 8 * n * n + 1
    assert (1, 2) in primes and (1, 3) in primes

    def valuation_sum(y):
        assert y
        val = 0
        for (i, j), q in primes.items():
            while y % q == 0:
                val += i * j
                y //= q
        return val

    for i, j in combinations(labels, 2):
        assert valuation_sum(x[i] - x[j]) == (i * j if side[i] == side[j] else 0)
    edges = set()
    for (a, r), (b, s) in product(permutations(A, 2), permutations(C, 2)):
        top = (x[a] - x[r]) * (x[b] - x[s])
        bot = (x[a] - x[b]) * (x[r] - x[s])
        assert bot - top == (x[a] - x[s]) * (x[r] - x[b])
        on = (valuation_sum(top) - valuation_sum(bot)) % M == 0
        assert on == (side[a] == side[s] != side[r] == side[b])
        if on:
            edges.add((a, r, b, s))
    assert len(edges) == n**4 // 8
    active = lambda a, r, b, s: (a, r, b, s) in edges or (a, r, s, b) in edges
    count = 0
    for a, r, b, s in edges:
        assert (a, r, s, b) not in edges
        for c, t, d, v in edges:
            if (a, r, d, v) in edges and (c, t, b, s) in edges:
                assert not active(a, c, b, d) and not active(r, t, s, v)
                count += 1
    assert count == 2 * (n // 2) ** 8
    return n * n * (n - 1) ** 2, len(edges), count


if __name__ == "__main__":
    argparse.ArgumentParser(description=__doc__).parse_args()
    if not __debug__:
        raise RuntimeError("Enable assertions to run this probe.")
    tests = [run(n) for n in (4, 6, 8)]
    print("quadruples, directed edges, clean corners:", *map(sum, zip(*tests)))
