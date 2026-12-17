#!/usr/bin/env python3
"""Check the minimal polynomial kernel and locator separation count for #4780."""

from itertools import combinations
from math import comb, prod

from probe_fixed_word import BLS, FIELDS, basis, grid, interpolate, pivots
from probe_locator_annihilator import cubic, direct, ratio


def rank(rows, p):
    return len(basis(rows, p))


def nullities(U, V, p, limit):
    """Kernel dimensions of U+zV on vectors of degree <= d, including the last row."""
    m = len(U[0])
    for d in range(limit + 1):
        rows = []
        for shift in range(d + 2):
            for u, v in zip(U, V):
                row = {}
                if shift <= d:
                    row.update({shift * m + i: a for i, a in enumerate(u)})
                if shift:
                    row.update({(shift - 1) * m + i: a for i, a in enumerate(v)})
                rows.append(row)
        yield (d + 1) * m - len(pivots(rows, p))


def kernel_degrees(U, V, p, b):
    # Successive first differences count degrees <= d, so second differences
    # give their multiplicities. No minimal degree exceeds b by the minor bound.
    values = [0, 0, *nullities(U, V, p, b)]
    degrees = []
    for d in range(b + 1):
        count = values[d + 2] - 2 * values[d + 1] + values[d]
        assert count >= 0
        degrees += [d] * count
    assert len(degrees) == len(U[0]) - b and sum(degrees) <= b
    return tuple(degrees)


def price(r, j, b):
    # r >= 1 when at least two distinct labels were selected.
    return b if j == 0 else comb(r + j - 1, r) + b * comb(r + j - 1, r - 1)


def witnesses(x, u, v, k, A, p):
    """Select one locator per finite label, using direct dual interpolation checks."""
    weights = [pow(prod(t - s for s in x if s != t), -1, p) for t in x]

    def check(w, L):
        return [
            sum(a * c * h * pow(t, i, p) for a, c, h, t in zip(w, L, weights, x)) % p
            for i in range(A - k)
        ]

    marks = {}
    for sites in combinations(range(len(x)), A):
        outside = set(range(len(x))) - set(sites)
        L = [prod(t - x[i] for i in outside) % p for t in x]
        z = ratio(check(u, L), check(v, L), p)
        if z is None or z in marks:
            continue
        y = [(a + z * c) % p for a, c in zip(u, v)]
        f = interpolate(x, y, sites[:k], p)
        assert all(y[i] == f[i] for i in sites)
        marks[z] = (L, [z, *f])

    labels, baseline = direct(x, u, v, k, A, p)
    assert labels.keys() == marks.keys()
    return marks, check, baseline


def analyze(marks, check, u, v, p):
    assert len(marks) >= 2
    labels = list(marks)
    locators, pairs = zip(*marks.values())
    r = rank([[a - b for a, b in zip(pair, pairs[0])] for pair in pairs], p)
    space = basis(locators, p)
    m = len(space)
    U, V = [list(zip(*(check(w, L) for L in space))) for w in (u, v)]
    images = [check(v, L) for L in locators]
    assert all(any(col) for col in images)
    b = rank(images, p)
    assert rank(V, p) == b

    def specialized(z):
        return rank(
            [[a + z * c for a, c in zip(row, col)] for row, col in zip(U, V)], p
        )

    # Compare ranks by specialization with deleting a column in the spanning family.
    drops = []
    for i, z in enumerate(labels):
        actual = specialized(z)
        assert actual == rank(images[:i] + images[i + 1 :], p)
        if actual < b:
            assert actual == b - 1
            drops.append(z)
    assert specialized(next(z for z in range(p) if z not in marks)) == b

    degrees = kernel_degrees(U, V, p, b)
    delta = sum(degrees)
    assert delta + len(drops) == b
    j = m - b
    cap = price(r, j, b)
    refined = price(r, j, delta) + len(drops)
    ordinary = comb(m - 1 + r, r)
    assert len(marks) <= refined <= cap <= ordinary
    print(
        "field",
        p,
        "labels",
        len(marks),
        "r,m,b",
        (r, m, b),
        "degrees",
        degrees,
        "drops",
        drops,
        "prices",
        (ordinary, cap, refined),
    )
    return (r, m - 1, ordinary), (b, degrees, drops, cap, refined)


def weighted(x, u, v, k, A, p):
    """Full-flat weights, specialized kernel costs and simultaneous-core deduction."""
    marks, check, _ = witnesses(x, u, v, k, A, p)
    fits = {}
    pairs = {}
    for sites in combinations(range(len(x)), k):
        g = tuple(interpolate(x, v, sites, p))
        G = frozenset(i for i, a in enumerate(g) if a == v[i])
        if len(G) >= A:
            fits[g] = G
        for z in marks:
            y = [(a + z * c) % p for a, c in zip(u, v)]
            f = tuple(interpolate(x, y, sites, p))
            H = frozenset(i for i, a in enumerate(f) if a == y[i])
            if len(H) >= A and not H <= G:
                pairs[z, f] = H

    def C(dim):
        return comb(dim + k, k + 1)

    locators, joint = [], set()
    total = 0
    for (z, _), H in pairs.items():
        total += C(len(H) - A + 1)
        for G in fits.values():
            J = H & G
            if len(J) >= A:
                joint.add(J)
                total -= C(len(J) - A + 1)
        outside = set(range(len(x))) - H
        for j in range(len(H) - A + 1):
            L = [pow(t, j, p) * prod(t - x[i] for i in outside) % p for t in x]
            assert all((a + z * c) % p == 0 for a, c in zip(check(u, L), check(v, L)))
            locators.append(L)

    space = basis(locators, p)
    U, V = [list(zip(*(check(w, L) for L in space))) for w in (u, v)]
    m, b = len(space), rank(V, p)
    j = m - b
    degrees = kernel_degrees(U, V, p, b)
    delta = sum(degrees)
    drops = []
    for z in marks:
        d = b - rank(
            [[a + z * c for a, c in zip(row, col)] for row, col in zip(U, V)], p
        )
        assert d >= 0
        if d:
            drops.append(d)
    assert sum(drops) + delta == b
    deduction = sum(C(len(J) - A + 1) for J in joint)
    cap = price(k + 1, j, delta) + sum(C(j + t) - C(j) for t in drops) - deduction
    assert len(marks) <= len(pairs) <= total <= cap <= C(m)
    print(
        "weighted",
        len(marks),
        len(pairs),
        "m,b",
        (m, b),
        "degrees",
        degrees,
        "drops",
        drops,
        "core deduction",
        deduction,
        "weight/cap",
        (total, cap),
    )
    return total, cap, degrees, drops, deduction


def product_quotient(marks, check, u, v, p):
    """The vertical direction of the pair flat replaces the full message space."""
    locators, pairs = zip(*marks.values())
    space = basis(locators, p)
    m = len(space)
    z0, *f0 = pairs[0]
    z1, *f1 = pairs[1]
    inv = pow(z1 - z0, -1, p)
    h = [(y - x) * inv % p for x, y in zip(f0, f1)]
    v0 = [(a - b) % p for a, b in zip(v, h)]
    u0 = [(a - b + z0 * c) % p for a, b, c in zip(u, f0, h)]
    W = basis(
        [[(a - b - (z - z0) * c) % p for a, b, c in zip(f, f0, h)] for z, *f in pairs],
        p,
    )
    r = len(W) + 1

    def product(a, L):
        return [x * y % p for x, y in zip(a, L)]

    zero = [0] * len(u)
    base = [zero] + [product(w, L) for w in W for L in space]
    extra = [product(v0, L) for L in space]
    b = rank([check(v, L) for L in space], p)
    a = rank(base + extra, p) - rank(base, p)
    assert b <= a <= m
    assert rank(base + extra + [product(u0, L) for L in space], p) == rank(base, p) + a
    assert len(marks) <= price(r, m - a, a) <= price(r, m - b, b)
    return r, m, b, a, price(r, m - b, b), price(r, m - a, a)


def controls():
    for p in (7, 17, 97, 65537, BLS):
        u = [0, 0, 0, 0, 1, 1]
        v = [0, 0, 1, 1, 2, 2]
        marks, check, baseline = witnesses(list(range(6)), u, v, 2, 4, p)
        assert set(marks) == {0, (p - 1) // 2, p - 1}
        assert baseline == (2, 2, 6)
        refined = product_quotient(marks, check, u, v, p)
        assert refined == (2, 3, 2, 3, 5, 3)
        print("six-site line", p, refined)

    p = 65537
    x = grid(8, p)
    u, v = [a * a % p for a in x], [a**3 % p for a in x]
    marks, check, _ = witnesses(x, u, v, 2, 3, p)
    assert len(marks) == 40
    assert product_quotient(marks, check, u, v, p) == (3, 6, 1, 1, 56, 56)
    selected = {z: marks[z] for z in (65264, 65536, 61186)}
    refined = product_quotient(selected, check, u, v, p)
    assert refined == (2, 3, 1, 3, 6, 3)
    print("product quotient", refined)

    for p in FIELDS[1:]:
        x = grid(16, p)
        u, v = cubic(x, p)
        marks, check, baseline = witnesses(x, u, v, 4, 8, p)
        assert len(marks) == 29
        measure, stats = analyze(marks, check, u, v, p)
        assert measure == baseline == (5, 8, 1287)
        assert stats == (4, (0, 1, 1, 1, 1), [], 630, 630)

    # A single exceptional label with a nonzero moving kernel.
    p = 65537
    x = grid(8, p)
    u = [1] + [0] * 7
    v = [0, 0] + [(0, 1, 2, 4)[i // 2] * (x[i] - x[1]) % p for i in range(2, 8)]
    marks, check, baseline = witnesses(x, u, v, 2, 4, p)
    measure, stats = analyze(marks, check, u, v, p)
    assert set(marks) == {0} | {pow(c * (x[0] - x[1]), -1, p) for c in (1, 2, 4)}
    assert measure == baseline == (2, 3, 10)
    assert stats == (2, (0, 1), [0], 9, 7)
    regular = {z: mark for z, mark in marks.items() if z}
    measure, stats = analyze(regular, check, u, v, p)
    assert measure == (1, 2, 3)
    assert stats == (1, (0, 1), [], 3, 3)
    assert len(marks) == 1 + stats[-1]

    assert weighted(x, u, v, 2, 4, p) == (23, 30, (0, 0, 1), [1], 0)
    persistent = weighted(x, [0] * 8, [0] * 4 + [1] * 4, 2, 4, p)
    assert persistent == (33, 33, (0, 0, 0), [2], 2)

    # Pure rank drops. The two residual supports of size two are disjoint.
    u = [1, 1] + [0] * 6
    v = [-1, -1, 1, 1] + [0] * 4
    marks, check, baseline = witnesses(x, u, v, 2, 6, p)
    assert set(marks) == {0, 1}
    measure, stats = analyze(marks, check, u, v, p)
    assert measure == baseline == (1, 1, 2)
    assert stats[:2] == (2, ()) and sorted(stats[2]) == [0, 1]
    assert stats[-2:] == (2, 2)


def budget_tests():
    B = BLS // 2**128
    assert comb(131, 65) > B > price(65, 65, 2)
    assert comb(139, 60) > B > price(60, 45, 35)
    # Maximize over all splits n = r + j, allowing each b up to the indicated cap.
    for cap, expected in (
        (1, 131),
        (2, 131),
        (3, 130),
        (4, 130),
        (16779504, 108),
        (12582912, 108),
        (6291456, 109),
    ):

        def peak(n):
            return max(price(r, n - r, cap) for r in range(1, n + 1))

        assert peak(expected - 1) <= B < peak(expected)
        print(
            "rank cap",
            cap,
            "necessary sum",
            expected,
            "preceding peak",
            peak(expected - 1),
        )


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("run with assertions enabled")
    controls()
    budget_tests()
