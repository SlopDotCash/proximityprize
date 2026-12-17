#!/usr/bin/env python3
"""Dimension 134 field rigidity. Exact checks of the written proof's bounds."""

if __name__ == "__main__":
    import argparse

    argparse.ArgumentParser(description=__doc__, allow_abbrev=False).parse_args()

from functools import cache
from math import comb

N = 2**30
D, A = N // 2 - 1, 549453955
G, E = A - D, N - A
B = 154095187621958656428822154526901524485
C132 = 140457559935390841199589537827082032850
C133 = 152898657406538036626065937717686053889


def fibre(r):
    """Upper envelope for every whole-fibre rank and each exceptional chart."""
    m = 135 - r
    ceiling = comb(130, r) + 80 * comb(r + 2, 3)
    assert sum(comb(r + a - 2, a) * max(0, m - a - 4) for a in range(m)) == comb(130, r)
    assert sum(comb(r + a - 2, a) for a in range(4)) == comb(r + 2, 3)
    assert ceiling < B
    for b in (1, 2, 3):
        v = m - b
        if b == 1:
            assert C133 + m * 2**v <= C133 + 80 * 2**79 < B
        else:
            lhs = m * b * (2048 + r + 1) ** (m - 1)
            assert lhs * 1024**77 <= 3 * 80 * 2128**79 * 1024**v
            assert lhs < (B - C132) * 1024**v
            assert 3 * 80 * 2128**79 < (B - C132) * 1024**77
    return ceiling


def small_coordinate(r):
    """All projected ranks 1 through 18, with all nonlarge class sizes."""
    m = 135 - r
    J = m // 2
    prev = 0
    for a in range(1, 19):
        terms = []
        old = 0
        for j in range(1, J + 1):
            count = comb(a + m - j, a)
            price = comb(r - a + j - 1, r - a)
            term = count * (price - old)
            assert term == count * comb(r - a + j - 2, r - a - 1)
            if j > 1:
                assert terms[-1] * (m - j + 1) * (r - a + j - 2) == term * (a + m - j + 1) * (j - 1)
                assert 4 * terms[-1] <= 3 * term
            terms.append(term)
            old = price
        assert prev <= terms[-1] and sum(terms) <= 4 * terms[-1]
        prev = terms[-1]
    assert 4 * (19 + m - J) * (J - 1) <= 3 * (m - J + 1) * (r - 18 + J - 2)
    assert (m - J) * (r - 18) >= 18 * (J - 1)
    assert C132 + 4 * prev < B
    return 4 * prev


def fixed_cost(r):
    """Binary branching after a family of true hits is held fixed."""
    s = 134 - r

    @cache
    def T(b, l):
        if b >= 19 or l >= 30:
            return comb(134 - b - l, s - l)
        assert (s + 6 + r + 2) - (2 * r - (r - b) + 5) - (6 + l) > 0
        return T(b + 2, l) + T(b, l + 1)

    for b in range(20):
        for l in range(31):
            assert T(b + 1, l) <= T(b, l) <= comb(134 - b - l, s - l)
    hits = sum(comb(9 + j, 9) * comb(114 - j, s - j) for j in range(30))
    misses = sum(comb(29 + j, j) * comb(104 - 2 * j, s - 30) for j in range(10))
    assert hits + misses == T(0, 0)
    assert hits <= sum(comb(9 + j, 9) * comb(114 - j, s - j) for j in range(s + 1)) == comb(124, s)
    return comb(124, s) + misses


def cubic(r):
    fixed = fixed_cost(r)
    s = 134 - r
    old = None
    for a in range(r // 3 + 1):
        H = (r + a) // 2 + 2
        squares = max(r * H // 2, (H - 1) ** 2 + r - H + 1)
        for x in range(1, H):
            assert x * x + (r - x) * min(x, H - x) <= squares
        pairs = r * r - squares
        J = 1 + r + pairs // 2 + pairs * (r - H) // 6
        assert old is None or J <= old
        old = J
        for w in range(7):
            assert (a + 1) * fixed + comb(r + s + w + 3, r) // J < B
    assert old and 27 * fixed + comb(143, r) // old < B
    return 27 * fixed + comb(143, r) // old


def heights(r):
    s = 134 - r
    assert E // s < G and E // (s // 2) < 2 * G
    assert comb(136, r) < (r + 1) * B
    assert E // G + 1 == 42 < s - 1
    assert E // ((G + 1) // 2) == 83
    assert (r - 4) * G > D and 2 * D < N
    for c in range(s + 7, 84):
        w = c - s
        assert c - 2 >= 2 * w - 1 and w > 1
    for u in range(r - 3, r + 1):
        assert u - 12 > r - 19
        assert 10 <= min(u - 2, s + 1) and 8 <= min(u - 1, s)
    for a in range(2, 10):
        assert (a + 1) ** 2 - (a - 1) ** 2 == 4 * a


def rank(i, j):
    if min(i, j) == 1:
        return i + j - 1
    if i == 2:
        return j + min(j, 10)
    if j == 2:
        return i + min(i, 8)
    return i + j + min(i + j - 3, j + 4, 8)


def profile():
    for i in range(1, 79):
        for j in range(1, 81):
            L = rank(i, j)
            assert L <= i * j
            if i >= 2:
                assert L > rank(i - 1, j)
                assert 2 * L >= rank(i - 1, j) + rank(i + 1, j)
            if j >= 2:
                assert L > rank(i, j - 1)
                assert 2 * L >= rank(i, j - 1) + rank(i, j + 1)
            if i >= 3 and j >= 2:
                cost = L - rank(i - 1, j) - 1
                if j == 2:
                    assert cost == int(i <= 8)
                elif i == 3:
                    assert cost == int(j <= 8) + int(j <= 9)
                else:
                    assert cost == int(i <= 7 and j <= 11 - i)


@cache
def graded(a, i, j):
    if a == 0:
        return j
    if a >= j or i == 1:
        return 0
    if a == 1:
        return i * j - rank(i, j)
    return graded(a, i - 1, j) + graded(a - 1, i, j - 1)


@cache
def total(i, j):
    if i == 1:
        return j
    if j == 1:
        return 1
    return total(i - 1, j) + total(i, j - 1) - (rank(i, j) - rank(i - 1, j) - 1)


def path(x, m):
    t = x + m

    def col(i, b):
        count = comb(t - i - 2, x - i + 1) - comb(t - i - b, x - i + 1)
        assert count == sum(comb(t - i - j, x - i) for j in range(3, b + 1))
        return count

    pencil = comb(t - 2, x - 1) + comb(t - 11, x)
    assert pencil == comb(t - 1, x) - sum(
        comb(t - 2 - j, x - 2) * min(9, j - 1) for j in range(2, m + 1)
    )
    cost = sum(comb(t - i - 2, x - i) for i in range(3, 9))
    cost += col(3, 8) + col(3, 9) + sum(col(i, 11 - i) for i in range(4, 8))
    assert pencil - cost == total(x, m) < B
    return pencil - cost


def main():
    if not __debug__:
        raise SystemExit("Run with assertions enabled")
    assert comb(134, 54) < B and comb(130, 65) < B
    profile()
    for i in range(1, 79):
        for j in range(1, 81):
            assert total(i, j) == sum(graded(a, i, j) for a in range(j))
    caps = []
    for r in range(55, 80):
        heights(r)
        caps.append((r, fibre(r), small_coordinate(r), fixed_cost(r), cubic(r)))
    for j, name in enumerate(("whole fibre", "small classes", "fixed", "cubic"), 1):
        print(name, max((row[j], row[0]) for row in caps))
    paths = [(path(r - d, 135 - r), r, d) for r in range(55, 80) for d in range(1, 4)]
    assert max(paths) == (149419111506811486334358879571507720698, 68, 1)
    print("projected contraction", max(paths))
    print("PASS: 25 dimension splits, 450 coordinate cases, 75 projected recurrences")


if __name__ == "__main__":
    main()
