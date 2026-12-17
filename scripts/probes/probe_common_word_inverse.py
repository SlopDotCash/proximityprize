#!/usr/bin/env python3
"""Check the rank deficit, block counting and sharp examples in common-word-inverse.md."""

import argparse
from itertools import combinations
from math import comb, prod

from probe_fixed_word import (
    FIELDS,
    basis,
    grid,
    interpolate,
    projection,
    span_check,
    system,
)

BUDGET = 154095187621958656428822154526901524485


def verify_recursion():
    upper = {}
    for r in range(2, 136):
        for s in range(1, 136):
            n = r + s
            d = comb(n, r)
            loss = comb(n - 2, r - 1)
            if r == 2:
                q = (s + 1) + sum(max(0, s - a) for a in range(1, s + 1))
            elif s == 1:
                q = r
            else:
                q = upper[r - 1, s] + upper[r, s - 1]
            assert q == d - loss and loss * n * (n - 1) == d * r * s
            upper[r, s] = q
            # Least integral density covered by the theorem.
            size = q + 1
            plain = size - (d - size) // r
            assert plain * r > comb(n, r - 1)
            assert d - plain < comb(n - 1, r)
    gap = 549453955 - 2**29 + 1
    assert (2**30) // gap == 85
    candidates = [r for r in range(2, 134) if upper[r, 134 - r] > BUDGET]
    assert candidates == list(range(min(candidates), max(candidates) + 1))
    print("134: unresolved by inverse result alone", min(candidates), max(candidates))
    print("central cap", upper[67, 67])


def check_examples(p):
    # The reserved point of mu_8 has two preimages. One is a common hit.
    x = grid(16, p)
    t = [a * a % p for a in x]
    y = [(a - 1) * b**3 % p for a, b in zip(x, t)]
    labels = list(combinations(sorted(set(t) - {1}), 3))
    marks = [tuple(i for i in range(16) if x[i] == 1 or t[i] in s) for s in labels]
    assert len(marks) == 35 and all(len(s) == 7 for s in marks)
    for count in (35, 34, 21):
        u, v, _ = span_check(x, y, 6, marks[:count], p, True)
        assert (len(u), len(v)) == (3, 5)
        products = basis(
            [[(a * b) % p for a, b in zip(f, locator)] for f in u for locator in v], p
        )
        assert len(products) == 7
        active = {
            t[i]
            for i in range(16)
            if any(f[i] for f in u) and any(locator[i] for locator in v)
        }
        assert active == set(t) - {1}
        for s, sites in zip(labels, marks[:count]):
            w = [(a - 1) * (b**3 - prod(b - c for c in s)) % p for a, b in zip(x, t)]
            assert tuple(j for j in range(16) if w[j] == y[j]) == sites
        assert min(len(set(a) - set(b)) for a, b in combinations(marks[:count], 2)) == 2
    print("constant + three two-site blocks", p)


def pencil_edge():
    # A rank-four product: U=<1,X>, V=<1,X²>. The two edge estimates agree.
    p = 97
    x = grid(8, p)
    rows = [[pow(t, j, p) for t in x] for j in range(4)]
    assert len(basis(rows, p)) == 4
    null = system(rows[:2], rows[::2], [0] * 8, p)
    assert null(0, 1) == 2
    print("full pencil edge", null(0, 1))


def sparse():
    # A repeated normalized secant: eight distinct decoders for ten pairs.
    p = 97
    x = list(range(8))
    y = [0, 0, 0, 1, 4, 11, 32, 9]
    marked = [(0, 1), (0, 3), (2, 3), (2, 4)]
    u, v, ys = span_check(x, y, 2, marked, p, True)
    assert (len(u), len(v)) == (2, 4)
    assert len(basis([[a * b % p for a, b in zip(f, locator)] for f in u for locator in v], p)) == 5
    assert len({tuple(interpolate(x, y, s, p)) for s in combinations(range(5), 2)}) == 8
    null = system(u, v, ys, p)
    for depth in range(6):
        assert projection(null, 4, depth) == [4, 3, 2, 1]
    assert null(0, 4) == 10
    # Replace the normalized word on the active sites by t^2 for completion.
    w = [a * a % p for a in x]
    assert (
        len({tuple(interpolate(x, w, s, p)) for s in combinations(range(5), 2)}) == 10
    )
    print("sparse input, old secants, stable count, new secants", 4, 8, 10, 10)


def main():
    parser = argparse.ArgumentParser(description=__doc__, allow_abbrev=False)
    parser.parse_args()
    if not __debug__:
        parser.error("assertions must be enabled")
    sparse()
    verify_recursion()
    pencil_edge()
    for p in (17, *FIELDS):
        check_examples(p)


if __name__ == "__main__":
    main()
