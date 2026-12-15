"""Exact checks of the affine variance, local boxes and two colored pencil graphs."""

import argparse

if __name__ == "__main__":
    argparse.ArgumentParser(description=__doc__, allow_abbrev=False).parse_args()

from collections import defaultdict
from itertools import combinations, product
from random import Random


def check(p, A, B):
    m, n = len(A), len(B)
    assert m >= 2 and n >= 2 and max(m, n) ** 2 <= p and not set(A) & set(B)

    def chi(x):
        value = pow(x, (p - 1) // 2, p)
        return value if value < 2 else -1

    def point(a, b):
        return ((a + b) % p, a * b % p)

    def line(x, y):
        u, v = x
        z, w = y
        assert x != y
        if u == z:
            return (None, u)
        h = (v - w) * pow(u - z, -1, p) % p
        return (h, (v - h * u) % p)

    def color(R, x):
        return chi(x * x - R[0] * x + R[1])

    def box(X, Y):
        return sum(
            sum(chi((c - a) * (c - b)) for c in Y) ** 2 for a, b in product(X, repeat=2)
        )

    weights = defaultdict(lambda: defaultdict(int))
    per_line = defaultdict(list)
    graphs = defaultdict(list)
    point_set = {point(*pair) for U in (A, B) for pair in combinations(U, 2)}
    for (a, b), (c, d) in product(combinations(A, 2), combinations(B, 2)):
        L = line(point(a, b), point(c, d))
        sign = chi((c - a) * (d - a) * (c - b) * (d - b))
        for v in (a, b, c, d):
            weights[v, False][L] += 2
            weights[v, True][L] += 2 * sign
        per_line[L].append((a, b, c, d, sign))
    cubic = 0
    for L, pairs in per_line.items():
        h, k = L
        i = len({(a, b) for a, b, c, d, sig in pairs})
        j = len({(c, d) for a, b, c, d, sig in pairs})
        assert len(pairs) == i * j
        assert len({sig for a, b, c, d, sig in pairs}) == 1
        cubic += (i + j) ** 3
        for x in range(p):
            R = (k, x) if h is None else (x, (h * x + k) % p)
            graphs[R].extend(pairs)

    all_vars = defaultdict(int)
    traces = [0, 0]
    for R in product(range(p), repeat=2):
        rows = defaultdict(int)
        edges = defaultdict(int)
        no_zeros = all(color(R, v) != 0 for v in A + B)
        for a, b, c, d, sig in graphs[R]:
            assert color(R, a) * color(R, b) == (0 if R == point(a, b) else sig)
            assert color(R, c) * color(R, d) == (0 if R == point(c, d) else sig)
            for v in (a, b, c, d):
                rows[v, False] += 2
                rows[v, True] += 2 * sig
            edges[a, b] += 2
            edges[c, d] += 2
        if R not in point_set:
            for (a, b), weight in edges.items():
                traces[int(a in B)] += 2 * weight**2
        for k, w in weights.items():
            all_vars[k] += (p * rows[k] - sum(w.values())) ** 2
            if k[1] and no_zeros:
                v = k[0]
                assert rows[k] == sum(
                    w * color(R, a) * color(R, b)
                    for (a, b), w in edges.items()
                    if v in (a, b)
                )
    assert max(traces) <= 8 * p * cubic
    for k, w in weights.items():
        directions = defaultdict(int)
        for (h, t), weight in w.items():
            directions[h] += weight
        assert all_vars[k] + p**2 * sum(
            x * x for x in directions.values()
        ) == p**3 * sum(x * x for x in w.values())
    for X, Y in ((A, B), (B, A)):
        total = box(X, Y)
        local = {}
        for v in X:
            local[v] = (
                sum(weights[v, True].values()) + len(Y) ** 2 + (len(X) - 1) * len(Y)
            )
            assert (
                box(tuple(x for x in X if x != v), Y)
                == total - 2 * local[v] + len(Y) ** 2
            )
        assert sum(local.values()) == total
        for i in range(1, len(X) + 1):
            for U in combinations(X, i):
                assert sum(local[v] for v in U) ** 2 <= total * box(U, Y)
        for signed in (False, True):
            assert sum(all_vars[v, signed] for v in X) <= 8 * p**3 * cubic
    return len(per_line), sum(1 for h, t in per_line if h is None)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions")
    rng = Random(3201)
    results = []
    centers = 0
    for p, m, n in [
        (5, 2, 2),
        (7, 2, 2),
        (11, 2, 3),
        (17, 4, 4),
        (23, 4, 3),
        (29, 5, 5),
        (37, 5, 6),
    ]:
        for _ in range(12):
            labels = tuple(rng.sample(range(p), m + n))
            results.append(check(p, labels[:m], labels[m:]))
            centers += p * p
    print(
        len(results),
        "rectangles,",
        centers,
        "pencil centers,",
        sum(x for x, _ in results),
        "active lines,",
        sum(y for _, y in results),
        "vertical",
    )
