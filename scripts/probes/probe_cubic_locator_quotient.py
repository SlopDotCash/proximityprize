#!/usr/bin/env python3
"""Exact cubic omission bounds, including arbitrary markings on small grids."""

import argparse
from collections import Counter
from functools import lru_cache
from itertools import combinations, product
from math import comb, prod
from random import Random

BUDGET = 154095187621958656428822154526901524485
CEILING = 150334559236740881313530621764097805032


def slots(r, h):
    """One representative for each independent deletion of size at most three."""
    pairs = r * r - max(r * h // 2, (h - 1) ** 2 + r - h + 1)
    return r + 1 + pairs // 2 + pairs * (r - h) // 6


def integer_partitions(total, largest):
    if not total:
        yield ()
    for x in range(1, min(total, largest) + 1):
        for rest in integer_partitions(total - x, x):
            yield (x,) + rest


def production():
    cases = []
    controls = 0
    for r in range(61, 73):
        s = 133 - r
        excess = 10 if r <= 62 else 9 if r <= 64 else 8
        row = []
        for a in range(r // 3 + 1):
            h = (r + a) // 2 + 2
            assert h < r
            assert a < r // 3 or h == 2 * r // 3 + 2
            m = slots(r, h)
            assert m > 0
            fixed = (a + 1) * comb(136 - a, s) // (s + 1)
            rest = comb(136 + excess, r) // m
            assert fixed + rest < BUDGET
            row.append((fixed + rest, r, a, excess))
            # Fill the other classes up to their largest legal size
            # to maximize the quadratic loss at each possible largest class.
            for x in range(1, h):
                width = min(x, h - x)
                count, rem = divmod(r - x, width)
                loss = x * x + count * width * width + rem * rem
                ordered = r * r - loss
                assert 1 + r + ordered // 2 + ordered * (r - h) // 6 >= m
                controls += 1
        cases.extend(row)
        print("largest population, r, a, excluded excess", max(row))
    assert max(cases) == (CEILING, 64, 0, 9)
    assert CEILING < BUDGET
    # The same relaxed table does not exclude one more degree at the centre.
    assert comb(145, 67) // slots(67, 46) > BUDGET
    exact = 0
    for r in range(4, 18):
        for sizes in integer_partitions(r, r):
            if len(sizes) < 2:
                continue
            for h in range(sum(sizes[:2]), r):
                ordered = r * r - sum(x * x for x in sizes)
                assert 1 + r + ordered // 2 + ordered * (r - h) // 6 >= slots(r, h)
                exact += 1
    print("bound cells, extreme partitions, small partitions", len(cases), controls, exact)


def rank(rows, p):
    """Row reduction over a prime field, with no numerical rank tolerance."""
    pivots = {}
    for row in rows:
        row = [a % p for a in row]
        for j, x in enumerate(row):
            if not x:
                continue
            if j not in pivots:
                inv = pow(x, -1, p)
                pivots[j] = [v * inv % p for v in row]
                break
            row[:] = [(v - x * w) % p for v, w in zip(row, pivots[j])]
    return len(pivots)


def subsets(t, cap):
    for j in range(min(cap, len(t)) + 1):
        for s in combinations(sorted(t), j):
            yield frozenset(s)


def control(space, d, p, q, y, tally):
    """Check the support classification on all compatible marked sets at once."""
    r = len(space)
    omega = frozenset(range(q))
    ev = [
        tuple(sum(b * pow(x, k, p) for k, b in enumerate(row)) % p for row in space)
        for x in range(q)
    ]
    assert rank(ev, p) == r and d + 2 <= q <= p

    @lru_cache(None)
    def height(t):
        return rank((ev[x] for x in t), p)

    def fits(t):
        return height(t) == rank((ev[x] + (y[x],) for x in t), p)

    targets = [t for t in subsets(omega, d + 2) if len(t) == d + 2 and fits(t)]
    if not targets:
        return
    tally["grids"] += 1
    tally["marked sets"] += len(targets)
    # The mark test includes the case of several markings for the same word.
    # We test linear independence within each target, where no distinctness
    # between different labels is needed.
    data = {}
    for target in targets:
        assert height(target) == r
        for t in subsets(target, d + 1):
            k = r - height(t)
            defect = d + 1 - len(t) - k
            assert defect >= 0
            if defect <= 1:
                data[t] = k
    top = max(data.values(), default=0)
    a = r - top if 3 * top > 2 * r else r // 3
    h = (r + a) // 2 + 2
    large = [t for t, k in data.items() if 2 * k > r + a] if 3 * top > 2 * r else []
    minimal = [t for t in large if not any(v < t for v in large)]
    fixed = [t for t in targets if any(v <= t for v in minimal)]
    if minimal:
        t0 = max(minimal, key=data.get)
        assert data[t0] == top
        for t in minimal:
            assert d - len(t) <= r - a
        tally["fixed"] += len(fixed)
    if len(minimal) >= 2:
        unions = {t | u for t, u in combinations(minimal, 2)}
        assert len(unions) == 1, (space, p, d, y, a, [(t, data[t]) for t in minimal])
        c = unions.pop()
        w = d + 1 - len(c)
        beta = height(c)
        assert 0 < w == r - beta
        parts = [c - t for t in minimal]
        assert sum(map(len, parts)) == len(frozenset.union(*parts))
        delta = {t: data[t] - w for t in minimal}
        assert delta[t0] == beta - a and sum(delta.values()) <= beta
        # Distinct quotient lines force even the affine gluing condition.
        assert fits(c)
        tally["glued unions"] += 1
        for t, u in combinations(minimal, 2):
            assert height(t) + height(u) == height(t & u) + height(t | u)
        charged = {t0} | {t for t in minimal if delta[t]}
        for t in minimal:
            if t not in charged:
                assert fits(t | t0) and height(t | t0) == height(t)
        assert len(charged) <= a + 1

    for target in targets:
        if target in fixed:
            continue
        tally["remaining"] += 1
        for t in subsets(target, d + 2):
            nullity = r - height(target - t)
            if len(t) - nullity <= 2:
                assert len(t) <= h
        b = frozenset()
        for x in sorted(target):
            if height(b | {x}) > len(b):
                b |= {x}
        assert len(b) == r
        omissions = [s for s in subsets(b, 3) if height(target - s) == r]
        if h < r:
            assert len(omissions) >= slots(r, h)
        products = []
        for s in omissions:
            basis = b - s
            for x in sorted(target - b):
                if height(basis | {x}) > len(basis):
                    basis |= {x}
            assert len(basis) == r and basis.isdisjoint(s)
            products.append(basis)
        matrix = [
            [prod((x - z) % p for x in basis for z in s) % p for basis in products]
            for s in omissions
        ]
        assert rank(matrix, p) == len(products)
        tally["independent products"] += len(products)


def regressions():
    tally = Counter()
    # Three candidate minimal sets. Vary the received values to test
    # which sets are simultaneously compatible on a single union.
    p = 11
    # The row reducer must not skip an entry that became nonzero.
    assert rank([[1, 1], [1, 0]], p) == rank([[1, 0], [1, 1]], p) == 2
    for offset in (0, 1):
        for d in (5, 6):
            # Require f(0)=f(1)=f(2). Here r=d-1 and the common
            # vanisher times 1,...,X^(d-3) is the complete subspace.
            space = [[1]] + [[0] * j + [0, 2, -3, 1] for j in range(d - 2)]
            for word in product(range(2), repeat=3):
                control(space, d, p, d + 4, word + (offset,) * (d + 1), tally)
    rng = Random(20261217)
    for p in (11, 17, 101):
        for r, d in ((3, 4), (4, 5), (5, 6), (6, 7), (6, 8)):
            q = d + 3
            for _ in range(6):
                space = [
                    [int(i == j) for j in range(r)] + [rng.randrange(p) for j in range(d + 1 - r)]
                    for i in range(r)
                ]
                control(space, d, p, q, [0] * q, tally)
    for key in (
        "fixed",
        "remaining",
        "glued unions",
        "independent products",
    ):
        assert tally[key] > 0, (key, tally)
    print("support controls", dict(tally))


if __name__ == "__main__":
    argparse.ArgumentParser(description=__doc__, allow_abbrev=False).parse_args()
    if not __debug__:
        raise SystemExit("Run with assertions enabled.")
    production()
    regressions()
    print("PASS. Arithmetic and small-grid regressions. The general geometric argument is written.")
