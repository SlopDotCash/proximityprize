#!/usr/bin/env python3
"""Exact certificates for the common-parameter secant gain.

This checks rank propagation, extremal chain lengths, path counts, degreewise
contraction and all budget comparisons. The geometric proof is written in
pp26-secantgain.md. Standard library only. No floating-point arithmetic.
"""

if __name__ == "__main__":
    import argparse

    argparse.ArgumentParser(description=__doc__, allow_abbrev=False).parse_args()

from functools import cache
from math import comb, factorial

N = 2**30
D = N // 2 - 1
A = 549453955
E, G = N - A, A - D
B = 154095187621958656428822154526901524485


def choose(n, k):
    if not 0 <= k <= n:
        return 0
    return factorial(n) // (factorial(k) * factorial(n - k))


def rank(i, j, p, q):
    assert 4 <= p < q
    if min(i, j) == 1:
        return i + j - 1
    if i == 2:
        return j + min(j, p)
    if j == 2:
        return i + min(i, q)
    return i + j + min(i + j - 3, p + i - 4, q - 2)


def check_ranks(p, q):
    for i in range(1, 72):
        for j in range(1, 73):
            val = rank(i, j, p, q)
            assert val <= i * j
            if i >= 2:
                assert val > rank(i - 1, j, p, q)
                assert 2 * val >= rank(i - 1, j, p, q) + rank(i + 1, j, p, q)
            if j >= 2:
                assert val > rank(i, j - 1, p, q)
                assert 2 * val >= rank(i, j - 1, p, q) + rank(i, j + 1, p, q)
            if i >= 3 and j >= 2:
                cost = val - rank(i - 1, j, p, q) - 1
                if j == 2:
                    assert cost == int(i <= q)
                elif i == 3:
                    assert cost == 1 + int(j <= p - 1)
                else:
                    assert cost == int(i <= q - p + 2 or j <= q + 1 - i)


def lengths(m, p, bound):
    assert p <= m <= p * bound
    left = m - p
    result = []
    for _ in range(p):
        t = min(left, bound - 1)
        result.append(1 + t)
        left -= t
    assert sum(result) == m
    for i in range(1, p + 1):
        assert sum(result[:i]) == min(i * bound, m - p + i)
    return result


def path(r, p, q, bound):
    m = 134 - r
    ls = lengths(m, p, bound)
    edge = sum(choose(r - 2 + sum(max(0, l - a) for l in ls), r - 1) for a in range(bound))
    if bound == m:
        assert edge == choose(132, r - 1) + choose(133 - p, r)

    def column(i, b):
        assert 3 <= b <= m
        count = choose(132 - i, r - i + 1) - choose(134 - i - b, r - i + 1)
        assert count == sum(comb(134 - i - j, r - i) for j in range(3, b + 1))
        return count

    cost = sum(choose(132 - i, r - i) for i in range(3, q + 1))
    cost += column(3, m) + column(3, p - 1)
    cost += sum(column(i, m if i <= q - p + 2 else q + 1 - i) for i in range(4, q - 1))
    return edge - cost


def graded(r, p, q, bound):
    m = 134 - r
    ls = lengths(m, p, bound)
    loss = [sum(min(l, a) for l in ls) for a in range(m)]

    @cache
    def w(a, i, j):
        if a == 0:
            return j
        if a >= j or i == 1:
            return 0
        if a == 1:
            return i * j - rank(i, j, p, q)
        if i == 2:
            return max(0, j - loss[a])
        return w(a, i - 1, j) + w(a - 1, i, j - 1)

    @cache
    def total(i, j):
        if j == 1:
            return 1
        if i == 2:
            return sum(max(0, j - a) for a in loss)
        cost = rank(i, j, p, q) - rank(i - 1, j, p, q) - 1
        return total(i - 1, j) + total(i, j - 1) - cost

    for i in range(2, r + 1):
        for j in range(1, m + 1):
            assert total(i, j) == sum(w(a, i, j) for a in range(j))
    result = total(r, m)
    total.cache_clear()
    w.cache_clear()
    return result


def conditions(r):
    s = 133 - r
    assert D // (r - 1) < G and E // s < G
    assert comb(136, s) < (s + 1) * B
    if r == 62 or r >= 68:
        assert comb(137, s) < (s + 1) * B
    assert comb(142, s) < comb(s + 2, 2) * B
    for k in range(2, 6):
        # Degree of the residual i=k+2 secant and the opposing rank bound.
        i = k + 2
        m = s + 1
        l = i + k - 1
        assert l <= min(r - 1, m)
        assert m + l < 2 * i + (m - 2)
    assert E // ((G + 1) // 2) == 83
    assert E // (4 * ((G + 1) // 2)) + 1 == 21
    assert E // (5 * ((G + 1) // 2)) + 1 == 17


def main():
    if not __debug__:
        raise SystemExit("Run with assertions enabled")
    for r in range(62, 72):
        conditions(r)
    profiles = [
        (5, 8, 0, (63, 64, 65, 66, 67, 68, 69)),
        (5, 10, 21, (64, 65, 66, 67, 68)),
        (5, 11, 21, (65, 66, 67, 68)),
        (6, 10, 17, (66, 67)),
        (6, 11, 17, (66,)),
        (6, 12, 17, ()),
        (7, 10, 0, ()),
    ]
    for p, q, height_cap, remaining in profiles:
        check_ranks(p, q)
        cells = []
        for r in range(62, 72):
            bound = height_cap or 134 - r
            value = path(r, p, q, bound)
            assert graded(r, p, q, bound) == value
            cells.append((value, r))
        assert tuple(r for v, r in cells if v > B) == remaining
        print("P, Q, chain ceiling:", p, q, height_cap or "none")
        print("largest passing cap and split", max((v, r) for v, r in cells if v <= B))
        print("above budget:", [(r, v) for v, r in cells if v > B])
        if p == 5 and q == 8:
            print("outer splits:", cells[0], cells[-1])
    print("PASS: seven rank profiles and 70 full degreewise recurrences")


if __name__ == "__main__":
    main()
