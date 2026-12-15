"""Dimension one, length 16. Weighted packings and projective certificates.

Run with Python 3, no dependencies. The projective checks use integer
polynomial identities, including in the exceptional characteristic three.
"""

import argparse

if __name__ == "__main__":
    argparse.ArgumentParser(description=__doc__, allow_abbrev=False).parse_args()
from collections import Counter
from functools import lru_cache
from itertools import combinations, combinations_with_replacement, permutations, product
from math import comb


def partitions(n, cap):
    if not n:
        yield ()
    for i in range(min(cap, n), 0, -1):
        for rest in partitions(n-i, i):
            yield (i,) + rest


def packing(t, weights):
    """Upper bound by the capacities for pairs and rich lines at each point."""
    counts = Counter(weights)
    bins = list(counts)
    pairs = list(combinations_with_replacement(bins, 2))
    initial = tuple(comb(counts[i], 2) if i == j else counts[i]*counts[j]
                    for i, j in pairs) + tuple(
        counts[i]*min(len(weights)-1, (16-i)//(t-i)) for i in bins)
    costs = []
    for v in product(*(range(counts[i]+1) for i in bins)):
        mass = sum(i*k for i, k in zip(bins, v))
        if mass < t or mass >= t+min(i for i, k in zip(bins, v) if k):
            continue
        selected = dict(zip(bins, v))
        costs.append(tuple(comb(selected[i], 2) if i == j else selected[i]*selected[j]
                           for i, j in pairs) + v)

    @lru_cache(None)
    def search(capacity):
        best = 0
        for cost in costs:
            if all(a >= b for a, b in zip(capacity, cost)):
                best = max(best, 1 + search(tuple(a-b for a, b in zip(capacity, cost))))
        return best

    return search(initial)


def covers(n, pairs, fixed):
    if not pairs:
        yield fixed
        return
    i, j = min(pairs)
    for k in range(j+1, n):
        edges = {(i, j), (i, k), (j, k)}
        if edges <= pairs:
            yield from covers(n, pairs-edges, fixed + [(i, j, k)])


def shapes(n):
    """Enumerate all triangle packings with the specified leave, up to relabeling."""
    if n == 8:
        used = set(zip(range(0, 8, 2), range(1, 8, 2)))
        group = [tuple(2*p[i//2]+((i%2)^v[i//2]) for i in range(8))
                 for p in permutations(range(4)) for v in product((0, 1), repeat=4)]
        fixed = []
    else:
        used = {(0, i) for i in range(1, 10)} | {(5, 6), (7, 8), (4, 9)}
        fixed = [(0, 4, 5), (0, 6, 7), (0, 8, 9)]
        used.update((i, j) for _, i, j in fixed)
        group = [(0,)+p+tuple(4+(2*i+s*j+(1-s)//2)%6 for j in range(6))
                 for s in (-1, 1) for i in range(3) for p in permutations((1, 2, 3))]

    def canonical(b):
        return min(tuple(sorted(tuple(sorted(p[x] for x in t)) for t in b)) for p in group)
    all_covers = list(covers(n, set(combinations(range(n), 2))-used, fixed))
    result = sorted({canonical(b) for b in all_covers})
    assert (len(all_covers), len(result)) == ((8, 1) if n == 8 else (18, 2))
    return result


# Integer polynomials in increasing order of powers, with zero represented by ().
def poly(*values):
    while values and not values[-1]:
        values = values[:-1]
    return values


def add(a, b, scale=1):
    v = [0]*max(len(a), len(b))
    for i, c in enumerate(a):
        v[i] += c
    for j, c in enumerate(b):
        v[j] += scale*c
    return poly(*v)


def mul(a, b):
    v = [0]*(len(a)+len(b))
    for i, c in enumerate(a):
        for j, d in enumerate(b):
            v[i+j] += c*d
    return poly(*v)


def cross(p, q):
    return tuple(add(mul(p[i], q[j]), mul(p[j], q[i]), -1)
                 for i, j in ((1, 2), (2, 0), (0, 1)))


def determinant(p, q, r):
    value = ()
    for x, y in zip(cross(p, q), r):
        value = add(value, mul(x, y))
    return value


def reconstruct(blocks, frame, start, steps):
    blocks = set(blocks)
    assert all(tuple(sorted(t)) not in blocks for t in combinations(frame, 3))
    o, a, x = (), (1,), (0, 1)
    points = dict(zip(frame, [(a, o, o), (o, a, o), (o, o, a), (a, a, a)]))
    i, j, k = start
    assert tuple(sorted(start)) in blocks
    points[i] = tuple(add(u, mul(x, v)) for u, v in zip(points[j], points[k]))
    for i, j, k, r, s in steps:
        assert tuple(sorted((i, j, k))) in blocks and tuple(sorted((i, r, s))) in blocks
        points[i] = cross(cross(points[j], points[k]), cross(points[r], points[s]))
    equations = [determinant(*(points[i] for i in b)) for b in sorted(blocks)]
    return [e for e in equations if e], points


def check_shapes():
    eight, = shapes(8)
    g = (1, -1, 1)
    eq, points = reconstruct(eight, (0, 1, 2, 3), (4, 0, 2),
                             [(6, 0, 3, 1, 4), (5, 1, 3, 2, 6), (7, 0, 5, 1, 2)])
    assert eq == [mul((-1,), g)]
    # The other 48 minors are units at any root, even in characteristic three.
    for b in combinations(range(8), 3):
        if b in eight:
            continue
        r = determinant(*(points[i] for i in b))
        while len(r) >= 3:
            r = add(r, mul((0,)*(len(r)-3)+(r[-1],), g), -1)
        c, d = (r+(0, 0))[:2]
        assert c*c+c*d+d*d == 1
    first, second = shapes(10)
    eq1, _ = reconstruct(first, (1, 2, 4, 5), (3, 1, 2),
                         [(7, 2, 4, 3, 5), (8, 1, 5, 3, 4), (9, 1, 7, 2, 5),
                          (0, 4, 5, 8, 9), (6, 0, 7, 1, 4)])
    assert sorted(eq1) == sorted([mul((0, -1), (1, -3, 1)), mul((0, 1, -2), g)])
    eq2, _ = reconstruct(second, (1, 2, 3, 5), (4, 1, 2),
                         [(7, 2, 5, 3, 4), (8, 1, 5, 2, 3), (9, 1, 7, 3, 5),
                          (0, 4, 5, 8, 9), (6, 0, 7, 1, 3)])
    f, h = (-1, 2, -3, 1), (1, -1, 0, 1)
    assert sorted(eq2) == sorted([mul((-1, 1), f), mul((-1, 1), h)])
    assert add(mul((-7, 3, 6), f), mul((-2, 15, -6), h)) == (5,)
    for shape in (eight, first, second):
        print(" ".join("".join(map(str, t)) for t in shape))
    assert sum(sum(t) % 8 == 0 for t in combinations(range(8), 3)) == 7


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Enable Python assertions.")
    for t, expected in enumerate((46, 28, 18, 14, 11, 10), 3):
        values = [(packing(t, w), w) for w in partitions(16, t-1)]
        assert max(values)[0] == expected
        if t == 3:
            assert {w.count(2) for b, w in values if b == 46} == {3, 4}
        print(f"agreement={t} partitions={len(values)} bound={expected}")
    check_shapes()
