"""Numerical checks of the signed weak-block proof, using only Python's standard library."""

import argparse
from cmath import exp, pi
from itertools import combinations, permutations, product
from random import Random


def run(p, n, rng):
    g = next(
        z for z in range(2, p) if len({pow(z, i, p) for i in range(p - 1)}) == p - 1
    )
    logs = {pow(g, i, p): i for i in range(p - 1)}
    chars = [
        {0: 0, **{x: exp(2j * pi * (i * logs[x] % (p - 1)) / (p - 1)) for x in logs}}
        for i in range(p - 1)
    ]
    chi = chars[(p - 1) // 2]
    jac = [
        sum(chi[z] * t[(1 - z) % p].conjugate() for z in logs) / (p - 1) for t in chars
    ]
    labels = rng.sample(range(p), 2 * n)
    X = lambda a, r, b, s: (a - b) * (r - s) * pow((a - s) * (r - b), -1, p) % p

    def values(A, C):
        return [
            (1 - X(a, r, b, s)) % p
            for (a, r), (b, s) in product(permutations(A, 2), permutations(C, 2))
        ]

    A, C = labels[:n], labels[n:]
    Y = values(A, C)
    V = [sum(t[y] for y in Y) / len(Y) for t in chars]
    weights = [{x: exp(2j * pi * rng.random()) for x in labels} for _ in range(4)]
    for i, t in enumerate(chars):
        f, h, j, k = weights
        total = sum(
            f[a] * h[r] * j[b] * k[s] * t[(1 - X(a, r, b, s)) % p]
            for (a, r), (b, s) in product(permutations(A, 2), permutations(C, 2))
        )
        B = {(a, b): t[(a - b) % p].conjugate() for a in A for b in C}
        R = {(a, r): f[a] * h[r] * t[(a - r) % p] for a, r in product(A, repeat=2)}
        S = {(b, s): j[b] * k[s] * t[(s - b) % p] for b, s in product(C, repeat=2)}
        expanded = sum(
            R[a, r] * B[a, s] * S[b, s] * B[r, b] for a, r, b, s in product(A, A, C, C)
        )
        assert abs(expanded - total) < 1e-9
    size = int(p**0.5)
    H = sorted(range(p - 1), key=lambda i: -abs(V[i]))[:size]
    mass = sum(abs(V[i]) for i in H)
    F = {0, (p - 1) // 2} | set(rng.sample(range(p - 1), (p - 1) // 3))
    survives = lambda s: [i for i in H if (s + i) % (p - 1) not in F]
    scores = [sum(abs(V[i]) for i in survives(s)) for s in range(p - 1)]
    assert abs(sum(scores) / (p - 1) - (1 - len(F) / (p - 1)) * mass) < 1e-9
    s = scores.index(max(scores))
    J = survives(s)
    val = lambda i: jac[(s + i) % (p - 1)] * V[i]
    part = max(
        (part for r in range(len(J) + 1) for part in combinations(J, r)),
        key=lambda t: abs(sum(map(val, t))),
    )
    expected = sum(map(val, part))
    actual = sum(
        chars[s][y].conjugate()
        * sum(jac[(s + i) % (p - 1)] * chars[(s + i) % (p - 1)][y] for i in part)
        for y in Y
    ) / len(Y)
    assert abs(actual - expected) < 1e-9
    assert abs(actual) >= (1 - len(F) / (p - 1)) * mass / p**0.5 / pi - 1e-9
    split = list(combinations(labels, n))
    ratios = [y for subset in split for y in values(subset, set(labels) - set(subset))]
    all_ratios = [X(*q) for q in permutations(labels, 4)]
    assert all(
        ratios.count(x) * len(all_ratios) == all_ratios.count(x) * len(ratios)
        for x in logs
    )
    for t in chars:
        tr = sum(
            abs(sum(t[(a - b) % p] * t[(r - b) % p].conjugate() for b in labels)) ** 2
            for a, r in product(labels, repeat=2)
        )
        v = sum(t[x].real for x in ratios) / len(ratios)
        assert v * len(all_ratios) >= tr - 3 * (2 * n) ** 4 / n - 1e-8
    return len(split), len(ratios), len(chars)


if __name__ == "__main__":
    argparse.ArgumentParser(description=__doc__).parse_args()
    if not __debug__:
        raise RuntimeError("Enable assertions to run this probe.")
    rng = Random(92504)
    result = [run(p, n, rng) for p, n in [(11, 2), (17, 3), (37, 3), (67, 4), (101, 4)]]
    print(
        "balanced splits, split quadruples, character checks:", *map(sum, zip(*result))
    )
