#!/usr/bin/env python3
"""Exact certificates for component rank loss and two-dimensional fibre compression.

Standard library only; no floating point. The universal geometry is a written
proof in pp26-nextsplit.md. Finite-field tests are regressions, not a transfer
argument or a prize solution.
"""

if __name__ == "__main__":
    import argparse

    argparse.ArgumentParser(description=__doc__, allow_abbrev=False).parse_args()

from functools import cache
from itertools import combinations, product
from math import comb
from fractions import Fraction as Q

NGRID = 2**30
D = NGRID // 2 - 1
A = 549453955
E, G = NGRID - A, A - D
B = 154095187621958656428822154526901524485
CEILING = 153772632259622133262371247405172545219


def choose(n, k):
    return comb(n, k) if 0 <= k <= n else 0


def triangular(n):
    return n * (n + 1) // 2


def packing(n, j):
    return Q(choose(n, j - 1), j) if j else Q(1)


@cache
def compressed(n, j, c):
    """Upper bound with residual degree j and codimension at least c.

    The original locator has j residual roots. Actual errors are inside the
    base, but arbitrary additional unmarked hits outside it are allowed.
    """
    if j < 0 or c > j:
        return Q(0)
    assert 0 <= c <= j and n >= j
    if j == 0:
        return Q(1)
    faces = sum(choose(c, k) * choose(n - c, j - 1 - k) for k in range(max(0, c - 1), c + 1))
    full = Q(faces, j)
    partial = Q(choose(n, j - 1), 1 + (j - 1) * (n - j + 1))
    return min(packing(n, j), full + partial)


def two_dimensional_caps(r=72, s=61, c=4):
    """All possible outside fibre counts and locator evaluation ranks.

    For a block of a fibres its supported restriction space has dimension b.
    Different blocks use disjoint coordinates, so their a's sum to <= n
    and their b's sum to <= z. Both resource bounds are valid separately.
    """
    d, m = s + c, s + 1
    base = d + r - 1
    inside = compressed(base, d, c)
    rows = []
    option_count = 0
    for n in range(1, 2 * d + 1):
        for z in range(max(1, min(n, d + 1) - c), min(n, m) + 1):
            k = m - z
            options = []
            for a in range(max(1, n - d), n):
                j = d - n + a
                for b in range(max(1, z - n + a), min(a, z, j + 1 - k) + 1):
                    codim = j + 1 - k - b
                    assert 0 <= codim <= c
                    value = compressed(base, j, codim)
                    options.append((value, a, b))
            option_count += len(options)
            full_zero = compressed(base, d - n, c + z - n) if n <= d else Q(0)
            if options:
                by_sites = n * max(v / a for v, a, b in options)
                by_rank = z * max(v / b for v, a, b in options)
                cap = inside + full_zero + min(by_sites, by_rank)
            else:
                cap = inside + full_zero
            rows.append((cap, n, z))
    return rows, option_count


def partitions(n, cap=None):
    if n == 0:
        yield ()
        return
    for a in range(min(n, cap if cap is not None else n), 0, -1):
        for tail in partitions(n - a, a):
            yield (a,) + tail


def component_checks():
    count = 0
    for w in range(1, 26):
        for parts in partitions(w):
            lhs = sum(level * triangular(q) for level, q in enumerate(parts, 1))
            assert lhs <= triangular(w)
            count += 1
    # Independent integer optimization over component budgets, with no
    # assumption that a maximizing partition is geometrically realizable.
    best = [0] * 73
    for total in range(1, 73):
        best[total] = max(best[total - a] + triangular(a) for a in range(1, min(69, total) + 1))
    assert best[72] == triangular(69) + triangular(3) == 2421
    assert choose(74, 2) - best[72] == 280
    print("component partition checks", count, "maximum loss", best[72])


def rank_floor(i, j):
    if min(i, j) == 1:
        return i + j - 1
    if i == 2:
        return j + min(j, 5)
    if j == 2:
        return i + min(i, 6)
    if (i, j) == (3, 3):
        return 9
    return i + j + 4


def contraction_checks():
    @cache
    def w(a, i, j):
        if a == 0:
            return j
        if a >= j or i == 1:
            return 0
        if a == 1:
            return i * j - rank_floor(i, j)
        value = w(a, i - 1, j) + w(a - 1, i, j - 1)
        return min(value, max(0, j - a - 4)) if i == 2 else value

    @cache
    def total(i, j):
        if i == 2:
            return j + choose(j - 4, 2)
        if j == 2:
            return 2 + max(0, i - 6)
        defect = rank_floor(i, j) - rank_floor(i - 1, j) - 1
        return total(i - 1, j) + total(i, j - 1) - defect

    for i in range(2, 73):
        for j in range(2, 63):
            assert total(i, j) == sum(w(a, i, j) for a in range(j))
    r, m = 72, 62
    boundary = sum(choose(r - 3 + m - j, r - 3) * (j + choose(j - 4, 2)) for j in range(3, m + 1))
    boundary += sum(choose(r - i + m - 3, m - 3) * (2 + max(0, i - 6)) for i in range(3, r + 1))
    path = boundary - (
        2 * choose(r + m - 6, r - 3)
        + 2 * choose(r + m - 7, r - 3)
        + choose(r + m - 7, r - 2)
        + choose(r + m - 7, r - 4)
    )
    assert total(r, m) == path == 136669840179188247373695935848401122250
    print("high-degree contraction", path)
    return path


def numerical_checks():
    assert (E, G) == (524287869, 12583044)
    assert E // 65 < G and 2 * (E // 65) < A
    assert E // 30 < 2 * G and A // G == 43
    assert choose(135, 72) // 30 < CEILING
    small_u = choose(138, 61) // 62
    small_v = choose(137, 72) // 73
    ordinary = Q(choose(139, 72), 280)
    full = compressed(138, 65, 4)
    rank_one = compressed(137, 65, 4) + max(
        compressed(137, 65 - t, max(0, 5 - t)) for t in range(1, 66)
    )
    rows, options = two_dimensional_caps()
    rank_two, n, z = max(rows)
    assert (n, z) == (6, 3)
    assert int(full) == 68671371130734107159951737742647372299
    assert int(rank_one) == 105514286542783046817392645841934121708
    assert rank_two == Q(56356863346430696444524664371713500227890, 419)
    assert int(rank_two) == 134503253810097127552564831436070406271
    assert int(ordinary) == CEILING < B
    assert max(small_u, small_v, int(full), int(rank_one), int(rank_two)) < CEILING
    assert B - CEILING == 322555362336523166450907121728979266
    assert all(cap < B for cap, _, _ in rows)
    print("small degree", small_u, small_v)
    print("degree-65 ordinary", int(ordinary), "margin", B - CEILING)
    print("compression full / rank one / rank two", int(full), int(rank_one), int(rank_two))
    print("outside rank cases", len(rows), "block options", options)


def rref(rows, p, width):
    rows = [[a % p for a in row] for row in rows]
    pivots = []
    for col in range(width):
        pivot = next((i for i in range(len(pivots), len(rows)) if rows[i][col]), None)
        if pivot is None:
            continue
        h = len(pivots)
        rows[h], rows[pivot] = rows[pivot], rows[h]
        inverse = pow(rows[h][col], -1, p)
        rows[h] = [a * inverse % p for a in rows[h]]
        for i in range(len(rows)):
            if i != h and rows[i][col]:
                factor = rows[i][col]
                rows[i] = [(a - factor * b) % p for a, b in zip(rows[i], rows[h])]
        pivots.append(col)
    return rows[: len(pivots)], pivots


def rank(rows, p, width):
    return len(rref(rows, p, width)[1])


def multiply(f, g, p):
    out = [0] * (len(f) + len(g) - 1)
    for i, a in enumerate(f):
        for j, b in enumerate(g):
            out[i + j] = (out[i + j] + a * b) % p
    return out


def root_poly(roots, p):
    f = [1]
    for x in roots:
        f = multiply(f, [-x, 1], p)
    return f


def evaluation(f, x, p):
    return sum(a * pow(x, i, p) for i, a in enumerate(f)) % p


def polynomial_space_checks():
    checks = 0
    # Include a deliberately collapsed outside restriction: all four sites
    # have proportional evaluation functionals. Counting their classes as
    # independent would lose precisely the rank information used above.
    for p in (11, 101, 1009):
        d = 6
        vanished = root_poly((1, 2, 3, 4), p)
        space = [[1] + [0] * d]
        space += [[0] * shift + vanished + [0] * (d - shift - 4) for shift in range(3)]
        assert rank([[evaluation(f, x, p) for f in space] for x in (1, 2, 3, 4)], p, 4) == 1
        for n in range(6, 10):
            universe = tuple(range(1, n + 1))
            m, c = len(space), d + 1 - len(space)
            surviving = 0
            for subset in combinations(universe, d - 1):
                rows = [[evaluation(f, x, p) for f in space] for x in subset]
                surviving += rank(rows, p, m) < m
            hypergeom = sum(choose(c, k) * choose(n - c, d - 1 - k) for k in range(c - 1, c + 1))
            assert surviving <= hypergeom
            checks += 1
    print("polynomial partial-face checks", checks)


def actual_label_checks():
    """Exhaust actual messages on two small fields, including extra marked misses."""
    count = 0
    for p in (11, 13):
        grid = tuple(range(10))
        # Degree-five centre versus degree-at-most-three messages.
        centre = [pow(x, 5, p) for x in grid]
        labels = []
        for coefficients in product(range(p), repeat=4):
            hits = [x for x, y in zip(grid, centre) if evaluation(coefficients, x, p) == y]
            if len(hits) < 4:
                continue
            # Mark four hits, even when a fifth agreement is available.
            marked = set(hits[:4])
            roots = tuple(x for x in grid if x not in marked)
            locator = root_poly(roots, p)
            assert all(
                (centre[x] - evaluation(coefficients, x, p)) * evaluation(locator, x, p) % p == 0
                for x in grid
            )
            labels.append((coefficients, locator, roots))
        assert labels
        d = 6
        space, _ = rref([row[1] for row in labels], p, d + 1)
        m = len(space)
        for outside in ((8,), (8, 9), (7, 8, 9)):
            n = len(outside)
            z = rank([[evaluation(f, x, p) for f in space] for x in outside], p, m)
            assert max(0, min(n, d + 1) - (d + 1 - m)) <= z <= min(n, m)
            # Check actual subspaces supported on disjoint outside blocks.
            dims = []
            for a in outside:
                other_rank = rank(
                    [[evaluation(f, x, p) for f in space] for x in outside if x != a], p, m
                )
                dims.append(z - other_rank)
            assert sum(dims) <= z
        count += len(labels)
        print("actual labels", p, len(labels), "locator dimension", m)
    print("actual shared-label identities", count)


def main():
    if not __debug__:
        raise SystemExit("Run with assertions enabled")
    component_checks()
    numerical_checks()
    assert contraction_checks() < CEILING
    polynomial_space_checks()
    actual_label_checks()
    print("PASS: exact arithmetic and regression checks")


if __name__ == "__main__":
    main()
