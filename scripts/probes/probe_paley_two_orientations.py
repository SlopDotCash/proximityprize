"""Enumerate the conditional convolution and incidence identities over small fields."""

import argparse
from cmath import exp, pi
from collections import Counter
from itertools import combinations, permutations, product
from fractions import Fraction
from math import comb
from math import isclose
from random import Random


def conv(a, b, p):
    c = Counter()
    for (x, u), (y, v) in product(a.items(), b.items()):
        c[x * y % p] += u * v
    return c


def localize(p, chars, mu, I, coeff):
    def value(x):
        return sum(coeff[i] * chars[i][x] for i in I)

    threshold = min(abs(value(x)) for x in mu)
    assert threshold > 0
    nu = {x: mu[x] * value(x).conjugate() / abs(value(x)) for x in mu}
    D = [sum(nu[x] * theta[x] for x in mu) for theta in chars]
    assert sum(abs(D[i]) for i in I) >= threshold * p**0.5 - 1e-10
    powers = {1: mu}
    Q = {1: sum(t * t for t in mu.values())}
    for j in range(1, 17):
        if j > 1:
            powers[j] = conv(powers[j - 1], mu, p)
            Q[j] = sum(t * t for t in powers[j].values())
            assert Q[j] <= Q[j - 1] + 1e-11
        assert sum(abs(D[i]) ** (2 * j) for i in I) / (p - 1) <= Q[j] + 1e-11
    j = min((1, 3, 7), key=lambda j: Q[j] ** 2 / Q[2 * j + 1] ** 3)
    k = 2 * j + 1
    L = 1 / Q[k]
    m = powers[k - 1]
    K = {x: v * L for x, v in powers[k].items()}
    assert max(m.values()) <= Q[j] + 1e-11
    assert max(K.values()) <= Q[j] * L + 1e-11
    assert isclose(sum(t * t for t in K.values()), L)
    T = {x: sum(v * K.get(x * u % p, 0) for u, v in m.items()) for x in range(1, p)}
    assert isclose(sum(mu[x] * T[x] for x in mu), 1)
    return T, m, K


def thinning():
    """Check the count-weighted law exactly for unequal and overlapping sets."""

    def counts(p, a_set, c_set):
        out = Counter()
        for (a, r), (b, s) in product(permutations(a_set, 2), permutations(c_set, 2)):
            if len({a, b, r, s}) != 4:
                continue
            x = (a - b) * (r - s) * pow((a - s) * (r - b), -1, p) % p
            out[pow(1 - x, -1, p)] += 1
        return out

    samples = 0
    for p, a, c, m, n in [
        (29, range(5), range(2, 9), 3, 4),
        (23, range(4), range(4, 9), 2, 5),
        (31, range(6), range(6), 3, 5),
        (17, range(3), range(6), 2, 4),
    ]:
        assert len(a) * len(c) > p / 2 >= m * n >= p / 4
        orig = counts(p, a, c)
        mult = comb(len(a) - 2, m - 2) * comb(len(c) - 2, n - 2)
        weighted = Counter()
        collisions = Fraction()
        for row, col in product(combinations(a, m), combinations(c, n)):
            sub = counts(p, row, col)
            samples += 1
            assert sub.total() > 0
            weighted.update(sub)
            collisions += Fraction(sum(v * v for v in sub.values()), sub.total())
        assert weighted == Counter({x: mult * r for x, r in orig.items()})
        assert (
            Fraction(sum(v * v for v in orig.values()), orig.total() ** 2)
            <= collisions / weighted.total()
        )
    return samples


def run(p, n, rng):
    g = next(
        x for x in range(2, p) if len({pow(x, i, p) for i in range(p - 1)}) == p - 1
    )
    logs = {pow(g, i, p): i for i in range(p - 1)}
    chars = [
        {x: exp(2j * pi * (i * logs[x] % (p - 1)) / (p - 1)) for x in logs}
        for i in range(p - 1)
    ]
    inv = lambda x: pow(x, -1, p)
    labels = rng.sample(range(p), 2 * n)
    A, C = labels[:n], labels[n:]
    count = Counter()
    for (a, r), (b, s) in product(permutations(A, 2), permutations(C, 2)):
        X = (a - b) * (r - s) * inv((a - s) * (r - b)) % p
        z = inv(1 - X)
        assert (z + inv(1 - inv(X))) % p == 1
        count[z] += 1
    law = {x: v / count.total() for x, v in count.items()}
    I, J = (rng.sample(range(p - 1), int(p**0.5)) for _ in range(2))
    coeff = [exp(2j * pi * rng.random()) / p**0.5 for _ in chars]
    score = lambda x, H: abs(sum(coeff[i] * chars[i][x] for i in H))
    vals = {x: min(score(x, I), score((1 - x) % p, J)) for x in law}
    level = sum(law[x] * v for x, v in vals.items()) / 2
    S = [x for x in law if vals[x] >= level]
    mass = lambda S: sum(law[x] for x in S)
    T, m, K = localize(p, chars, {x: 1 / len(S) for x in S}, I, coeff)
    U, h, R = localize(p, chars, {(1 - x) % p: T[x] / len(S) for x in S}, J, coeff)
    lhs = sum(T[x] * U[(1 - x) % p] for x in S)
    assert isclose(lhs, len(S))
    assert mass(S) ** 2 <= len(S) * sum(t * t for t in law.values()) + 1e-10
    inc = 0
    for (u, a), (v, b) in product(m.items(), h.items()):
        for x, t in K.items():
            y = v * (1 - x * inv(u)) % p
            inc += a * b * t * R.get(y, 0)
    restricted = sum(
        a * b * K.get(z * u % p, 0) * R.get((1 - z) * v % p, 0)
        for (u, a), (v, b), z in product(m.items(), h.items(), S)
    )
    assert isclose(lhs, restricted)
    assert restricted <= inc + 1e-9
    return count.total(), len(m) * len(h) * len(K)


if __name__ == "__main__":
    argparse.ArgumentParser(description=__doc__, allow_abbrev=False).parse_args()
    if not __debug__:
        raise RuntimeError("Run this check without -O")
    print("exact thinning samples:", thinning())
    rng = Random(29346)
    cases = [
        run(p, n, rng)
        for p, n in [(11, 3), (17, 4), (29, 5), (41, 3), (67, 4), (101, 5)]
    ]
    print("quadruples and incidence candidates:", *map(sum, zip(*cases)))
