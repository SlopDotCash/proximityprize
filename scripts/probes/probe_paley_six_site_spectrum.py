"""Check the scaled six-site argument using only Python's standard library."""
from cmath import exp, pi
from collections import Counter
from itertools import permutations, product
from math import isclose, sqrt
from random import Random


def check(p, n, rng):
    g = next(i for i in range(2, p) if len({pow(i, k, p) for k in range(p - 1)}) == p - 1)
    logs = {pow(g, k, p): k for k in range(p - 1)}
    inv = lambda x: pow(x, -1, p)
    labels = rng.sample(range(p), 2 * n)
    A, C = labels[:n], labels[n:]

    def ratio(a, b, r, s):
        return (a - b) * (r - s) * inv((a - s) * (r - b)) % p

    mu = Counter(ratio(a, b, r, s) for a, r in permutations(A, 2)
                 for b, s in permutations(C, 2))
    arrays = Counter()
    canonical = {}
    for a, r, t in permutations(A, 3):
        for b, s, w in permutations(C, 3):
            X = tuple(ratio(a, b, i, j) for i in (r, t) for j in (s, w))
            chart = lambda z: (z - b) * inv(z - a) % p
            orbit = tuple(chart(z) * inv(chart(r)) % p for z in (t, s, w))
            if X in canonical:
                assert canonical[X] == orbit
            canonical[X] = orbit
            arrays[X] += 1
    assert len(set(canonical.values())) == len(canonical)
    for X in arrays:
        x, y, z, w = X
        assert (x - 1) * (w - 1) % p == (y - 1) * (z - 1) % p
        assert len({1, x, y}) == len({1, z, w}) == 3

    H = rng.sample(range(p - 1), (p - 1) // 3)
    coeff = {j: exp(2j * pi * rng.random()) for j in H}
    char = lambda j, x: exp(2j * pi * (j * logs[x] % (p - 1)) / (p - 1))
    f = {x: sum(coeff[j] * char(j, x) for j in H) / len(H) for x in logs}
    K = {x: sum(char(j, x) for j in H) / len(H) for x in logs}
    prob = {x: c / mu.total() for x, c in mu.items()}
    t = sum(prob[x] * abs(f[x]) for x in prob)
    bval = {x: (f[x] / abs(f[x]) if abs(f[x]) >= t / 2 else 0) for x in prob}
    lhs = sum(prob[x] * prob[u] * bval[x].conjugate() * bval[u] * K[x * inv(u) % p]
              for x, u in product(prob, repeat=2))
    rhs = sum(abs(sum(prob[x] * bval[x].conjugate() * char(j, x)
                      for x in prob)) ** 2 for j in H) / len(H)
    assert abs(lhs - rhs) < 1e-10 and rhs >= t * t / 4 - 1e-10

    M = {(x, u): sqrt(abs(f[u])) * abs(K[x * inv(u) % p])
         for x, u in product(prob, repeat=2)}
    mean = sum(prob[x] * prob[u] * M[x, u] for x, u in M)
    assert mean + 1e-10 >= sqrt(t / 2) * t ** 2 / 4
    pair = {(x, y): sum(prob[u] * M[x, u] * M[y, u] for u in prob)
            for x, y in product(prob, repeat=2)}
    all_c4 = 0
    distinct = 0
    for a, b in product(A, C):
        R, S = set(A) - {a}, set(C) - {b}
        for (r, t1), (s, w) in product(product(R, repeat=2), product(S, repeat=2)):
            v = pair[ratio(a, b, r, s), ratio(a, b, r, w)] * pair[
                ratio(a, b, t1, s), ratio(a, b, t1, w)]
            all_c4 += v
            if r != t1 and s != w:
                distinct += v
    assert all_c4 / (n ** 2 * (n - 1) ** 4) + 1e-10 >= mean ** 4
    assert isclose(distinct, sum(m * pair[x, y] * pair[z, w]
                                 for (x, y, z, w), m in arrays.items()))
    mass = sum(m ** 2 for m in arrays.values()) * sum(m ** 2 for m in prob.values()) ** 2
    grid = {(x, y): sum((M[x, u] * M[y, u]) ** 2 for u in prob)
            for x, y in pair}
    weight = sum(grid[x, y] * grid[z, w] for x, y, z, w in arrays)
    assert distinct ** 2 <= mass * weight + 1e-9
    # Enumerate all triples without enumerating both axes simultaneously.
    # The two sequences must agree in the ratio of their differences.
    counts = Counter()
    q = {z: max(abs(f[inv(z)]) ** 2, abs(K[z]) ** 2) for z in logs}
    for a, x, y in permutations(logs, 3):
        counts[(y - a) * inv(x - a) % p] += q[a] * q[x] * q[y]
    assert sum(m ** 2 for m in counts.values()) + 1e-9 >= weight
    return arrays.total(), len(arrays), len(arrays) * len(mu) ** 2


if __name__ == "__main__":
    import argparse

    argparse.ArgumentParser(description=__doc__, allow_abbrev=False).parse_args()
    if not __debug__:
        raise RuntimeError("Enable assertions to verify this calculation")
    rng = Random(1234)
    cases = [check(p, n, rng) for p, n in [(11, 3), (17, 4), (29, 5),
                                          (41, 3), (67, 4), (101, 5)]]
    print("sextuples, arrays by instance, scaled arrays:", *map(sum, zip(*cases)))
