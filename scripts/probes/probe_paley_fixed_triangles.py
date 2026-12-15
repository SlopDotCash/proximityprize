"""Small-field arithmetic checks for the shifted-energy and triangle bounds."""

import argparse
from collections import Counter
from itertools import permutations, product
from math import isclose
from random import Random


def conv(a, b, p):
    c = Counter()
    for (x, u), (y, v) in product(a.items(), b.items()):
        c[x * y % p] += u * v
    return c


def localization(mu, p):
    powers = {1: mu}
    for i in range(2, 8):
        powers[i] = conv(powers[i - 1], mu, p)
    Q = {i: sum(a * a for a in c.values()) for i, c in powers.items()}
    j = min((1, 3), key=lambda j: Q[j] / Q[2 * j + 1] ** 2)
    m, n = powers[2 * j], powers[2 * j + 1]
    B, M = Q[2 * j + 1], Q[j]
    assert max(m.values()) <= M + 1e-11 and max(n.values()) <= M + 1e-11
    F = {x: sum(a * n.get(u * x % p, 0) for u, a in m.items()) / B for x in mu}
    assert isclose(sum(F[x] * a for x, a in mu.items()), 1)
    return F, m, n, B


def run(p, k, rng):
    inv = lambda x: pow(x, -1, p)
    ratio = lambda x, y: (1 - x) * inv(1 - y) % p
    S = rng.sample(range(2, p), k)
    T = {(1 - x) % p for x in S}
    D = T | {inv(t) for t in T}
    pairs = list(product(S, repeat=2))
    a = Counter(ratio(x, y) for x, y in pairs)
    E = sum(t * t for t in a.values())
    mu = {x: sum(a[ratio(x, y)] for y in S) / E for x in S}
    F, m, n, B = localization(mu, p)
    nu = {y: sum(a[ratio(x, y)] * F[x] for x in S) / E for y in S}
    G, h, l, C = localization(nu, p)
    assert isclose(sum(a[ratio(x, y)] * F[x] * G[y] for x, y in pairs), E)
    rhs = diagonal = 0
    for (u, f), (v, g) in product(m.items(), h.items()):
        grouped = Counter()
        for x, y in pairs:
            c = n.get(u * x % p, 0) * l.get(v * y % p, 0) / (B * C)
            grouped[ratio(x, y)] += c
            diagonal += f * g * c * c
        rhs += f * g * sum(t * t for t in grouped.values())
    assert E <= rhs + 1e-8 and diagonal <= 1 / (B * C) + 1e-8
    hits = 0
    for (x, y), (z, w) in product(pairs, repeat=2):
        if ratio(x, y) != ratio(z, w):
            continue
        hits += 1
        u, v = rng.sample(range(1, p), 2)
        assert ((u * x - u) * (v * w - v) - (v * y - v) * (u * z - u)) % p == 0
        if x != z:
            assert len({u, u * x % p, u * z % p}) == len({v, v * y % p, v * w % p}) == 3
    assert hits == E
    r = Counter(x * y % p for x, y in product(D, repeat=2))
    ED = sum(t * t for t in r.values())
    assert ED <= 16 * E
    assert sum(r[inv(x)] for x in D) ** 2 <= ED * len(D)
    assert E == sum(x * w % p == y * z % p for x, y, z, w in product(T, repeat=4))
    labels = rng.sample(range(p), min(10, p - 1))
    A, C = labels[: len(labels) // 2], labels[len(labels) // 2 :]
    count = triangles = 0
    orbit = {}
    for (a, b), (s, t, v) in product(permutations(A, 2), permutations(C, 3)):
        u = lambda x: (a - x) * inv(b - x) % p
        x, y, z = [u(i) * inv(u(j)) % p for i, j in ((s, t), (t, v), (v, s))]
        assert x * y * z % p == 1
        canonical = (u(t) * inv(u(s)) % p, u(v) * inv(u(s)) % p)
        assert orbit.setdefault((x, y, z), canonical) == canonical
        count += 1
        triangles += int(all(e in D for e in (x, y, z)))
    n = len(C)
    check_triangles = 0
    for a, b in permutations(A, 2):
        coords = {x: (a - x) * inv(b - x) % p for x in C}
        directed = {
            (s, t) for s, t in permutations(C, 2) if coords[s] * inv(coords[t]) % p in T
        }
        reverse = {(t, s) for s, t in directed}
        edges = directed | reverse
        c, e, u = len(directed & reverse), len(edges), len(directed)
        t = sum(
            (i, j) in edges and (j, k) in edges and (k, i) in edges
            for i, j, k in permutations(C, 3)
        )
        assert 2 * u == e + c and 2 * e * e <= n * (n * e + t)
        assert 4 * n * n * u <= n**4 + 2 * n * t + 2 * n * n * c
        check_triangles += t
    assert triangles == check_triangles
    return E, count, triangles


if __name__ == "__main__":
    argparse.ArgumentParser(description=__doc__, allow_abbrev=False).parse_args()
    if not __debug__:
        raise RuntimeError("Run this check without -O")
    rng = Random(902)
    results = [
        run(p, k, rng)
        for p, k in [
            (11, 3),
            (13, 5),
            (17, 7),
            (19, 4),
            (23, 7),
            (29, 5),
            (37, 6),
            (41, 7),
        ]
    ]
    print(
        "quotient coincidences, ordered five-tuples, triangles:",
        *map(sum, zip(*results)),
    )
