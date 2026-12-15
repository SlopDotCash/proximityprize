"""Finite regression for paley-paired-products.md, using integer arithmetic only."""

import argparse

if __name__ == "__main__":
    argparse.ArgumentParser(description=__doc__, allow_abbrev=False).parse_args()

from collections import Counter
from itertools import combinations, permutations, product
from random import Random


def check(p, A, B):
    n = len(A)
    assert 2 <= n == len(B) and n * n <= p and set(A).isdisjoint(B)

    def chi(t):
        value = pow(t, (p - 1) // 2, p)
        return value if value <= 1 else -1

    def point(c, d):
        return ((c + d) % p, c * d % p)

    def line(P, Q):
        x, z = P
        u, w = Q
        assert P != Q
        if x == u:
            return (None, x)
        h = (w - z) * pow(u - x, -1, p) % p
        return (h, (z - h * x) % p)

    X = {point(a, b) for a, b in combinations(A, 2)}
    Y = Counter(point(c, d) for c, d in product(B, repeat=2))
    assert X.isdisjoint(Y) and len(X) + len(Y) == n**2
    all_lines = {}
    for P, Q in combinations(X | set(Y), 2):
        all_lines.setdefault(line(P, Q), set()).update((P, Q))
    occ = Counter(len(v) for v in all_lines.values())
    assert max(occ) <= 2 * n
    for t in occ:
        assert sum(r for k, r in occ.items() if k >= t) * t**3 <= 512 * n**4

    total = n**3 * (n - 1)
    signed = collisions = infinite = 0
    multiplicities = []
    posterior = Counter()
    for a, b in permutations(A, 2):
        M = {c: (c - a) * pow(c - b, -1, p) % p for c in B}
        by_value = {}
        counts = Counter()
        for c, d in product(B, repeat=2):
            v = M[c] * M[d] % p
            k = line(point(a, b), point(c, d))
            assert by_value.setdefault(v, k) == k
            counts[v] += 1
            den = (c + d - a - b) % p
            assert (den == 0) == (v == 1)
            if den:
                y = (c * d - a * b) * pow(den, -1, p) % p
                assert (y - a - v * (y - b)) % p == 0
                sign = chi((y - a) * (y - b))
            else:
                y, sign = None, 1
                infinite += 1
            posterior[a, y, b] += 1
            assert sign == chi(v) == chi((c - a) * (c - b) * (d - a) * (d - b))
            signed += sign
        assert len(set(by_value.values())) == len(counts)
        for v, k in by_value.items():
            assert counts[v] == sum(Y[P] for P in all_lines[k])
        collisions += sum(r * r for r in counts.values())
        multiplicities.extend(counts.values())

    S = sum(chi(c - a) for a in A for c in B)
    box = sum(
        sum(chi((c - a) * (d - a)) for a in A) ** 2 for c, d in product(B, repeat=2)
    )
    assert signed + n**3 == box and box * n**4 >= S**4
    assert infinite * n <= total
    assert sorted(multiplicities) == sorted(posterior.values())
    by_lines = sum(
        2 * len(X & pts) * sum(Y[P] for P in pts) ** 2 for pts in all_lines.values()
    )
    assert collisions == by_lines
    assert collisions <= 65536 * ((2 * n).bit_length() - 1) * total
    for t in set(multiplicities):
        assert sum(r for r in multiplicities if r >= t) * t <= 16384 * total
    mass = 0
    for size, count in enumerate(sorted(multiplicities, reverse=True), 1):
        mass += count
        assert (mass * n**2) ** 2 <= 384**2 * size * total**2
    assert mass == total
    return total, infinite, collisions


def main():
    if not __debug__:
        raise RuntimeError("Enable Python assertions")
    rng = Random(415)
    checks = []
    for p in (5, 7, 11):
        for A in combinations(range(p), 2):
            for B in combinations(sorted(set(range(p)) - set(A)), 2):
                checks.append(check(p, A, B))
    for p, n in ((11, 3), (17, 4), (29, 5), (53, 7), (101, 10), (173, 13)):
        checks.append(check(p, tuple(range(n)), tuple(range(n, 2 * n))))
        for _ in range(8):
            labels = rng.sample(range(p), 2 * n)
            checks.append(check(p, labels[:n], labels[n:]))
    draws, poles, collisions = map(sum, zip(*checks))
    print(
        f"{len(checks)} rectangles, {draws} ordered draws, {poles} points at infinity, "
        f"{collisions} ordered conditional collisions"
    )


if __name__ == "__main__":
    main()
