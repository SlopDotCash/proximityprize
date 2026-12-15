#!/usr/bin/env python3
"""Exact projected support tests and controls, using prime-field arithmetic."""
import argparse

if __name__ == "__main__":
    argparse.ArgumentParser(description=__doc__, allow_abbrev=False).parse_args()

from itertools import combinations, product
from math import comb


def dot(a, b, p):
    return sum(x * y for x, y in zip(a, b, strict=True)) % p


def minus(a, c, b, p):
    return tuple((x - c*y) % p for x, y in zip(a, b, strict=True))


def times(a, c, p):
    return tuple(x*c % p for x in a)


def reduce_row(a, echelon, p):
    for pivot, row in echelon:
        if a[pivot]:
            a = minus(a, a[pivot], row, p)
    return a


def extend(echelon, rows, p):
    for row in rows:
        r = reduce_row(row, echelon, p)
        if any(r):
            j = next(i for i, x in enumerate(r) if x)
            r = times(r, pow(r[j], -1, p), p)
            other = [(i, minus(a, a[j], r, p)) if a[j] else (i, a) for i, a in echelon]
            echelon = tuple(sorted(other + [(j, r)]))
    return echelon


def annihilator(space, dim, p):
    pivot = dict(space)
    for i in range(dim):
        if i not in pivot:
            yield tuple(-pivot[j][i] % p if j in pivot else int(i == j) for j in range(dim))


def points(space, p):
    """All normalized projective points of a subspace."""
    for i, (_, x) in enumerate(space):
        rest = space[i+1:]
        for coeff in product(range(p), repeat=len(rest)):
            v = x
            for c, (_, y) in zip(coeff, rest, strict=True):
                v = minus(v, c, y, p)
            yield v


def projected_profile(p, sites, k, e):
    """Return the largest number of classes plus one, an upper bound until separated."""
    d = len(sites)-k
    assert 0 <= e < d
    columns = [tuple(pow(x, j, p) for j in range(d)) for x in sites]
    spaces = [extend((), cols, p) for cols in combinations(columns, e)]
    duals = [tuple(annihilator(w, d, p)) for w in spaces]
    best = 1
    visited = 0
    for anchor, anchor_dual in zip(spaces, duals, strict=True):
        for v in points(anchor, p):
            walls = []
            for dual in duals:
                b = next((a for a in dual if dot(a, v, p)), None)
                if b is None:
                    continue
                b = times(b, pow(dot(b, v, p), -1, p), p)
                rows = (minus(a, dot(a, v, p), b, p) for a in dual)
                walls.append((extend((), rows, p), b))
            # Generate sums of annihilators instead of intersections of primal spaces.
            todo = {w for w, _ in walls}
            done = set()
            while todo:
                space = todo.pop()
                done.add(space)
                if not any(any(reduce_row(a, space, p)) for a in anchor_dual):
                    continue
                visited += 1
                forms = set()
                for w, b in walls:
                    larger = extend(space, (a for _, a in w), p)
                    if larger == space:
                        forms.add(reduce_row(b, space, p))
                    elif len(larger) <= d-2 and larger not in done:
                        todo.add(larger)
                best = max(best, len(forms)+1)
    return best, visited


def direct(p, sites, k):
    """Brute-force every row pair modulo the code, without parity checks or rank tests."""
    n = len(sites)
    words = [(0,)*k + x for x in product(range(p), repeat=n-k)]
    code = [tuple(sum(c * pow(x, i, p) for i, c in enumerate(coeff)) % p for x in sites)
            for coeff in product(range(p), repeat=k)]
    supports = [s for size in range(k+1, n+1) for s in combinations(range(n), size)]
    fit = {x: sum(1 << j for j, s in enumerate(supports)
                  if any(all(x[i] == f[i] for i in s) for f in code)) for x in words}
    masks = [sum(1 << j for j, s in enumerate(supports) if len(s) >= n-e)
             for e in range(n-k)]
    best = [0] * len(masks)
    for a, b in product(words, repeat=2):
        bad = [fit[minus(a, z, b, p)] & ~fit[b] for z in range(p)]
        for e, m in enumerate(masks):
            best[e] = max(best[e], sum(bool(t & m) for t in bad))
    return best


def check():
    for p, sites, k in [(5, (1, 2, 3, 4), 1), (7, (0, 1, 2, 4, 6), 2),
                        (7, tuple(range(1, 7)), 3), (11, (0, 2, 3, 7), 2)]:
        actual = direct(p, sites, k)
        profile = [projected_profile(p, sites, k, e)[0] for e in range(len(sites)-k)]
        for bound, exact in zip(profile, actual, strict=True):
            assert exact <= bound
            for b in range(1, p):
                if 1 + comb(b, 2) < p:
                    assert (bound > b) == (exact > b)
        print(f"p={p} n={len(sites)} k={k}: direct {actual}, projected {profile}")
    # Reproduce the exceptional and ordinary octagon intersection counts.
    for p, expected in [(17, 7), (41, 6)]:
        sites = tuple(x for x in range(1, p) if pow(x, 8, p) == 1)
        bound, visited = projected_profile(p, sites, 4, 2)
        assert 1 + comb(bound-1, 2) < p and bound == expected
        print(f"p={p} octagon at two errors: {bound} labels, {visited} test spaces")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run with Python assertions enabled.")
    check()
