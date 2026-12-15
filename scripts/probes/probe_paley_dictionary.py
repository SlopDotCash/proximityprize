"""Exact checks for paired-product posteriors and the variable-partner example."""

import argparse

if __name__ == "__main__":
    argparse.ArgumentParser(description=__doc__, allow_abbrev=False).parse_args()

from collections import Counter
from fractions import Fraction as Q
from itertools import combinations, permutations, product
from math import isqrt
from random import Random


def chi(x, p):
    v = pow(x, (p - 1) // 2, p)
    return v if v < 2 else -1


def sign(a, b, y, p):
    return 1 if y is None else chi((y - a) * (y - b), p)


def mobius(a, b, x, p):
    return 1 if x is None else (x - a) * pow(x - b, -1, p) % p


def inverse(a, b, v, p):
    return None if v == 1 else (v * b - a) * pow(v - 1, -1, p) % p


def check_variable(n, p):
    assert p > 8 * n**2 + 1
    assert all(x % j for x in (n, p) for j in range(2, isqrt(x) + 1))
    g = next(
        x for x in range(2, p) if len({pow(x, i, p) for i in range(p - 1)}) == p - 1
    )
    h = {pow(g, 2 * (1 + 2 * n * i + i * i % n), p) for i in range(n)}
    assert len(h) == n and not h.intersection({0, 1})
    counts = Counter(x * y % p for x, y in product(h, repeat=2))
    assert max(counts.values()) == 2 and len(counts) == n * (n + 1) // 2
    assert all(chi(x, p) == 1 for x in h)
    a = 0
    labels = [*range(p), None]
    rows = {}
    for b in range(1, n):
        for u, v in ((a, b), (b, a)):
            partners = [inverse(a, b, x, p) for x in h]
            assert all(y is not None and y not in (u, v) for y in partners)
            products = Counter(
                mobius(u, v, c, p) * mobius(u, v, d, p) % p
                for c, d in product(partners, repeat=2)
            )
            assert max(products.values()) == 2
            assert all(sign(u, v, inverse(u, v, x, p), p) == 1 for x in products)
        rows[b] = [sign(a, b, y, p) for y in labels]
        assert rows[b].count(1) == (p - 1) // 2
    for b, c in product(rows, repeat=2):
        dot = sum(x * y for x, y in zip(rows[b], rows[c], strict=True))
        assert dot == p * (b == c) - chi(a - b, p) * chi(a - c, p)


def check_common(p, a, anchors, partners):
    n = len(partners)
    assert n == len(anchors) + 1 and a not in anchors
    assert not set(partners).intersection([*anchors, a])
    coords = {c: pow(c - a, -1, p) for c in partners}
    rows = {}
    for b in anchors:
        t = (b - a) % p
        row = Counter()
        for c, d in product(partners, repeat=2):
            x, y = coords[c], coords[d]
            z = (x + y - t * x * y) % p
            v = mobius(a, b, c, p) * mobius(a, b, d, p) % p
            out = inverse(a, b, v, p)
            assert z == (0 if out is None else pow(out - a, -1, p))
            assert (z - x) * pow(1 - t * x, -1, p) % p == y
            assert sign(a, b, out, p) == chi(v, p)
            row[z] += 1
        rows[b] = row
    # Two different old-coordinate prescriptions coincide at most once.
    lines = []
    for b, x in product(anchors, coords.values()):
        m = pow(1 - (b - a) * x, -1, p)
        lines.append((m, -m * x % p))
    assert len(lines) == len(set(lines))

    feasible = {z: {b for b in anchors if rows[b][z]} for z in range(p)}
    total = (n - 1) * n * n
    mass = {z: Q(sum(rows[b][z] for b in anchors), total) for z in range(p)}
    assert sum(mass.values()) == 1
    ip = {
        (b, c): sum(rows[b][z] * rows[c][z] for z in range(p))
        for b, c in product(anchors, repeat=2)
    }
    collision = sum(w * w for w in mass.values())
    assert collision == Q(sum(ip.values()), total**2)
    height = max(max(row.values()) for row in rows.values())
    off_diag = max(ip[b, c] for b, c in permutations(anchors, 2))
    assert collision <= Q(height, total) + Q(off_diag, n**4)
    r = 2
    common = max(
        len(rows[b].keys() & rows[c].keys()) for b, c in combinations(anchors, r)
    )
    # An actual adaptive selector, scored by overlap rather than by the sign.
    codes = [
        {b: Q(int(b in s), len(s)) for b in anchors}
        for s in (anchors, anchors[:1], anchors[1::2], anchors[::2])
    ]
    s = 4
    overlap = light = heavy = Q(0)
    for z, w in mass.items():
        if not w:
            continue

        def contribution(q, w=w, z=z):
            return sum(min(w * q[b], Q(rows[b][z], total)) for b in anchors)

        q = max(codes, key=contribution)
        overlap += contribution(q)
        for b in feasible[z]:
            x = min(w * q[b], Q(rows[b][z], total))
            if q[b] > Q(1, s):
                heavy += x
            else:
                light += x
    assert 0 <= overlap == heavy + light <= 1
    assert heavy <= Q(height * p * s, total)
    # Distinct draws integrate exactly against the support intersections.
    for q in codes:
        score = sum(
            q[b] * q[c] for z in range(p) for b, c in permutations(feasible[z], 2)
        )
        assert score <= common * (1 - sum(x**2 for x in q.values()))
    return total


def main():
    rng = Random(20261212)
    draws = cases = 0
    for n, p in ((5, 211), (7, 397), (11, 983), (13, 1361), (17, 2333)):
        check_variable(n, p)
    for p, n in ((17, 4), (31, 5), (43, 6), (67, 7), (97, 9), (127, 11)):
        for _ in range(4):
            sample = rng.sample(range(p), 2 * n)
            left, right = sample[:n], sample[n:]
            for a in left:
                draws += check_common(p, a, [b for b in left if b != a], right)
                cases += 1
    print(f"{cases} common-set rows, {draws} draws, 5 variable-partner models checked")


if __name__ == "__main__":
    main()
