#!/usr/bin/env python3
"""Exact checks for pp26-distinctfields.md. All comparisons are integral.

Checks the asymmetric product-rank proof by graded contraction, a summed
recurrence, and a first-exit path count. Tests near-line alternatives and
the whole-fibre cut count separately. The geometric steps are written.
"""

if __name__ == "__main__":
    import argparse

    argparse.ArgumentParser(description=__doc__, allow_abbrev=False).parse_args()

from functools import cache
from math import comb, factorial

B = 154095187621958656428822154526901524485
C = 149321369887915407299655464012044066185
PREVIOUS = 140457559935390841199589537827082032850


def choose(n, k):
    if not 0 <= k <= n:
        return 0
    return factorial(n) // (factorial(k) * factorial(n - k))


def floor_rank(i, j, m):
    if min(i, j) == 1:
        return i + j - 1
    if i == 2:
        return 2 * j
    if j == 2:
        return i + min(i, 7)
    return 2 * j + i + (min(i - 3, 3) if j <= m - 5 else 0)


def graded(i_max, m):
    """All degrees separately. No assumptions about the actual ranks attaining L."""

    @cache
    def w(a, i, j):
        if a == 0:
            return j
        if i == 1 or a >= j:
            return 0
        if a == 1:
            return i * j - floor_rank(i, j, m)
        return w(a, i - 1, j) + w(a - 1, i, j - 1)

    @cache
    def total(i, j):
        if i == 1 or j == 1:
            return j
        loss = floor_rank(i, j, m) - floor_rank(i - 1, j, m) - 1
        assert loss >= 0
        return total(i - 1, j) + total(i, j - 1) - loss

    for j in range(1, m + 1):
        for i in range(1, i_max + 1):
            assert floor_rank(i, j, m) <= i * j
            assert total(i, j) == sum(w(a, i, j) for a in range(j))
    out = total(i_max, m)
    w.cache_clear()
    total.cache_clear()
    return out


def path(r, m):
    assert r + m == 134

    def column(i, a, b):
        value = choose(135 - i - a, r - i + 1) - choose(134 - i - b, r - i + 1)
        assert value == sum(comb(134 - i - j, r - i) for j in range(a, b + 1))
        return value

    assert choose(132, r) == sum((j - 1) * comb(132 - j, r - 2) for j in range(2, m + 1))
    return (
        choose(133, r)
        - choose(132, r)
        - sum(choose(132 - i, r - i) for i in range(3, 8))
        - 2 * column(3, 3, m)
        - sum(column(i, 3, m - 5) for i in range(4, 7))
    )


def cut_count(r, m):
    """The slowest allowed cutting schedule after three excess conditions."""

    def remaining(t):
        return max(0, m - t - min(t, 3))

    @cache
    def w(a, i, t):
        if a == 0:
            return remaining(t)
        if i == 1 or a >= remaining(t):
            return 0
        return w(a, i - 1, t) + w(a - 1, i, t + 1)

    total = 0
    for a in range(m):
        value = w(a, r, 0)
        assert value == comb(r + a - 2, a) * remaining(a)
        total += value
    baseline = sum(comb(r + a - 2, a) * max(0, m - a - 3) for a in range(m))
    assert baseline == choose(130, r)
    assert total == baseline + 3 + 2 * (r - 1) + comb(r, 2)
    assert total <= choose(130, r) + 73 * choose(73, 2) < C
    w.cache_clear()
    return total


def exceptional_checks():
    cases = 0
    for a in range(2, 6):
        for b in range(a + 1, 6):
            for c in range(b + 1, 6):
                assert (b == a + 1 and a <= 3) or (c == b + 1 and b == 4)
                cases += 1
    assert 2 * 73 * 2121**73 // 1024**72 == 18206429317965976798907136027
    assert PREVIOUS * 1024**72 + 2 * 73 * 2121**73 < C * 1024**72
    assert PREVIOUS + 73 * 2**107 < C
    for m in range(62, 74):
        r = 134 - m
        assert (r - 1) + (m // 2 - 1) <= 107
        for b in (1, 2):
            v = m - b
            assert 2 * 1024 + r + 1 <= 2121
            assert 2121 ** (v + 1) * 1024**72 <= 2121**73 * 1024**v
    print("near-line profiles", cases, "eigen and projection comparisons passed")


def vector_controls():
    # Polynomial-vector spaces ⊕_i t^[0,d_i) e_i. Generic whole-fibre rank
    # is exactly sum min(d_i,a), by independent Vandermonde matrices.
    checks = 0
    for m in range(8, 36):
        for a in range(1, m):
            for b in range(m - a):
                lengths = [l for l in (a, b, m - a - b) if l]
                rho = lambda n: sum(min(n, l) for l in lengths)
                if rho(3) < 6:
                    assert m - max(lengths) in (1, 2)
                if rho(5) < 7:
                    assert m - max(lengths) == 1
                checks += 1
    print("direct-sum fibre controls", checks)


def main():
    if not __debug__:
        raise SystemExit("Run with assertions enabled")
    exceptional_checks()
    vector_controls()
    cases = []
    for r in range(61, 73):
        m = 134 - r
        test = graded(r, m)
        assert test == path(r, m) < B
        full = cut_count(r, m)
        print("r, s, product path, whole fibres:", r, m - 1, test, full)
        cases.append((test, r))
    assert max(cases) == (C, 67)
    assert B - C == 4773817734043249129166690514857458300
    print("PASS: 12 asymmetric product and whole-fibre bounds, margin", B - C)


if __name__ == "__main__":
    main()
