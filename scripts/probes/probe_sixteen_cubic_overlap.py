#!/usr/bin/env python3
"""Exact overlap prices for sixteen-site cubic MCA; no numerical optimizer.

Universal geometric arguments are written in sixteen-cubic-overlap.md.
The finite-field controls check the implementation, not those quantifiers.
"""

import sys

sys.dont_write_bytecode = True
from fractions import Fraction as Q
from functools import lru_cache
from itertools import combinations
from math import comb, prod
from random import Random

if not __debug__:
    raise RuntimeError("Assertions must be enabled")


@lru_cache(None)
def gram(j, a, b, c, d):
    # Cells 00,01,10,11 for two eight-sets. Ordered disjoint pairs.
    if j == 0:
        return 1
    answer = 0
    if a and d:
        answer += 2 * a * d * gram(j - 1, a - 1, b, c, d - 1)
    if b and c:
        answer -= 2 * b * c * gram(j - 1, a, b - 1, c - 1, d)
    return answer


def kernel(j, t):
    return Q(gram(j, t, 8 - t, 8 - t, t), 2**j * prod(range(9 - j, 9)) ** 2)


def cubic(t):
    return Q(3, 16) * (t - 4) * (t - 2) * (t - 1)


def quadratic(t):
    return Q(15, 16) * t * (t - 4)


def certificate():
    for t in range(9):
        assert kernel(1, t) == Q(t - 4, 4)
        assert kernel(2, t) == Q(15 * t * t - 120 * t + 224, 224)
        assert kernel(3, t) == Q((t - 4) * (13 * t * t - 104 * t + 168), 672)
        assert cubic(t) == 1 + Q(177, 26) * kernel(1, t) + 14 * kernel(2, t) + Q(126, 13) * kernel(
            3, t
        )
        assert quadratic(t) == 1 + 15 * kernel(1, t) + 14 * kernel(2, t)
    assert [cubic(t) for t in range(9)] == [
        Q(-3, 2),
        0,
        0,
        Q(-3, 8),
        0,
        Q(9, 4),
        Q(15, 2),
        Q(135, 8),
        Q(63, 2),
    ]
    assert all(quadratic(t) <= 0 for t in range(5)) and quadratic(8) == 30
    assert cubic(8) + Q(9, 4) * 16 + 3 * 4 == Q(159, 2)
    assert cubic(8) + Q(9, 4) * 16 == Q(135, 2)
    # Three-subset packing: triples through a point use disjoint pairs.
    assert 8 * ((8 - 1) // 2) // 3 == 8
    assert 6 * ((6 - 1) // 2) // 3 == 4
    feasible = [(s, l) for s in range(80) for l in range(73) if 320 * s + 378 * l <= 27300]
    assert max(s + l for s, l in feasible) == 84
    assert (79, 5) in feasible
    print(
        "exact positive kernels and prices: eight-hit weak family <=79; head caps6,5,4 give84,67,30"
    )


def binary_boundary():
    # An overlap countermodel only; no field rows, labels or cubics are supplied.
    family = [
        frozenset(x for x in range(16) if (a & x).bit_count() % 2 == b)
        for a in range(1, 16)
        for b in (0, 1)
    ]
    assert len(set(family)) == 30 and all(len(s) == 8 for s in family)
    assert all(len(s & t) in (0, 4) for s, t in combinations(family, 2))
    assert all(len(s & t & u) < 4 or s & t == s & u == t & u for s, t, u in combinations(family, 3))
    assert max(sum(T <= s for s in family) for T in map(frozenset, combinations(range(16), 4))) == 3
    energy = sum(quadratic(len(s & t)) for s in family for t in family)
    assert energy == 30**2
    print(
        "binary affine-hyperplane boundary:30 supports, overlaps0/4, triple-flower rule, four-anchor cap3; NOT an MCA witness"
    )


def census(p, xs, rows, name, expected=None):
    heads, chosen = {}, {}
    for T in combinations(range(16), 4):
        prediction = []
        for x in xs:
            value = [0, 0]
            for i in T:
                weight = 1
                for j in T:
                    if i != j:
                        weight = weight * (x - xs[j]) * pow(xs[i] - xs[j], -1, p) % p
                for h in (0, 1):
                    value[h] += weight * rows[i][h]
            prediction.append(tuple(v % p for v in value))
        prediction = tuple(prediction)
        if prediction in heads:
            continue
        core, groups = set(), {}
        for j in range(16):
            u, v = ((rows[j][h] - prediction[j][h]) % p for h in (0, 1))
            if u == v == 0:
                core.add(j)
            else:
                label = -u * pow(v, -1, p) % p if v else p
                groups.setdefault(label, set()).add(j)
        heads[prediction] = frozenset(core)
        for label, fresh in groups.items():
            support = tuple(sorted(core | fresh))
            if len(support) < 8:
                continue
            word = tuple((u + label * v) % p if label != p else v for u, v in prediction)
            record = (len(support), support, word)
            if label not in chosen or record < chosen[label]:
                chosen[label] = record
    coremax = max(map(len, heads.values()))
    if expected is not None:
        assert coremax == expected
    records = list(chosen.items())
    # Pairwise overlap is the FULL core of the head obtained from the two sections.
    for (g, (_, S, f)), (h, (_, T, k)) in combinations(records, 2):
        intersection = frozenset(S) & frozenset(T)
        assert len(intersection) < min(len(S), len(T))
        if len(intersection) < 4:
            continue
        if g == p:
            pred = tuple(((k[j] - h * f[j]) % p, f[j]) for j in range(16))
        elif h == p:
            pred = tuple(((f[j] - g * k[j]) % p, k[j]) for j in range(16))
        else:
            v = tuple((f[j] - k[j]) * pow(g - h, -1, p) % p for j in range(16))
            pred = tuple(((f[j] - g * v[j]) % p, v[j]) for j in range(16))
        assert heads[pred] == intersection
    short = [frozenset(S) for _, (size, S, _) in records if size == 8]
    if coremax <= 6:
        for s in short:
            n5 = sum(len(s & t) == 5 for t in short if s != t)
            n6 = sum(len(s & t) == 6 for t in short if s != t)
            assert n6 <= 4 and n5 + 2 * n6 <= 16
        assert len(short) <= 79
        assert 320 * len(short) + 378 * (len(records) - len(short)) <= 27300
        assert len(records) <= 84
    marked = [frozenset(S[:8]) for _, (_, S, _) in records]
    for j in (1, 2, 3):
        assert sum(kernel(j, len(s & t)) for s in marked for t in marked) >= 0
    if coremax <= 5:
        assert all(len(s & t) <= 5 for s, t in combinations(marked, 2))
        assert all(sum(len(s & t) == 5 for t in marked if s != t) <= 16 for s in marked)
        assert len(records) <= 67
    if coremax <= 4:
        assert all(len(s & t) <= 4 for s, t in combinations(marked, 2))
        assert len(records) <= 30
    print(
        name,
        "max head",
        coremax,
        "labels",
        len(records),
        "long chosen supports",
        len(records) - len(short),
    )
    return len(records)


def controls():
    rng = Random(3106)
    for p in (17, 19, 97):
        for trial in range(2):
            census(
                p,
                list(range(1, 17)),
                [(rng.randrange(p), rng.randrange(p)) for _ in range(16)],
                "random F_" + str(p) + " #" + str(trial),
            )
    p = 65537
    for c in (4, 5, 6):
        rows = [(0, 0)] * c
        for gamma in range(3 if c == 6 else 2):
            for _ in range(8 - c):
                v = rng.randrange(1, p)
                rows.append((-gamma * v % p, v))
        rows += [(rng.randrange(p), rng.randrange(p)) for _ in range(16 - len(rows))]
        count = census(p, list(range(1, 17)), rows, "prescribed weak head " + str(c), expected=c)
        assert count >= (3 if c == 6 else 2)
    # Guard control: the frozen29 witness is rich and is outside all three new caps.
    from probe_sixteen_cubic_extra import values
    from probe_sixteen_cubic_double_extra import OWNERS

    z = pow(3, (p - 1) // 16, p)

    def ev(a):
        return sum(v * pow(z, i, p) for i, v in enumerate(a)) % p

    H = [[tuple(ev(a) for a in h) for h in row] for row in values()]
    rows = [H[j][h] if h is not None else (43951, 43285) for j, h in enumerate(OWNERS)]
    assert (
        census(p, [pow(z, j, p) for j in range(16)], rows, "frozen29 rich control", expected=7)
        == 29
    )


if __name__ == "__main__":
    certificate()
    binary_boundary()
    controls()
