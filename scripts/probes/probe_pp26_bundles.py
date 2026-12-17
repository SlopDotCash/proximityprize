"""Exact checks for multiplicity in rational pencil powers.

Standalone standard-library arithmetic. Matrix specializations are regression
checks, not evidence of genericity or independence of characteristic. The
field-uniform generic Hermite argument is written in pp26-bundles.md.
"""

if __name__ == "__main__":
    import argparse

    argparse.ArgumentParser(description=__doc__, allow_abbrev=False).parse_args()

from functools import cache
from itertools import combinations_with_replacement
from math import comb

N = 2**30
D = N // 2 - 1
A = 549453955
MIN_HITS = 546457892
BLS = 52435875175126190479447740508185965837690552500527637822603658699938581184513
B = BLS // 2**128
OLD = 140457559935390841199589537827082032850
CEILING = 130210942532276696181699819029880187378


def choose(n, k):
    return comb(n, k) if 0 <= k <= n else 0


def rank_floor(i, j):
    """Input from the written independent-secant proof, not proved by this code."""
    if min(i, j) == 1:
        return i + j - 1
    if i == 2:
        return j + min(j, 4)
    if j == 2:
        return i + min(i, 5)
    if (i, j) == (3, 3):
        return 8
    return i + j + 3


@cache
def graded(a, i, j):
    if a == 0:
        return j
    if i == 1 or a >= j:
        return 0
    if a == 1:
        return i * j - rank_floor(i, j)
    if i == 2:
        return max(0, j - 4 * a)
    return graded(a, i - 1, j) + graded(a - 1, i, j - 1)


def edge3(j):
    assert j >= 3
    return (
        j
        + 1
        + (j - 3) * (j - 2)
        + sum(choose(j - 4 * b + 1, 2) for b in range(2, (j - 1) // 4 + 1))
    )


def edge_other(i):
    assert i >= 4
    return 2 * i - 3 + choose(i - 4, 2)


@cache
def cap(i, j):
    assert min(i, j) >= 3
    if i == 3:
        return edge3(j)
    if j == 3:
        return edge_other(i)
    return cap(i - 1, j) + cap(i, j - 1)


def path_cap(i, j):
    assert min(i, j) >= 4
    return sum(choose(i - 4 + j - y, i - 4) * edge3(y) for y in range(4, j + 1)) + sum(
        choose(i - x + j - 4, j - 4) * edge_other(x) for x in range(4, i + 1)
    )


def arithmetic():
    assert B == 154095187621958656428822154526901524485
    assert MIN_HITS == D + D // 56 + 1 <= A
    # Three independent calculations: graded dynamic programming, edge
    # recurrence, and the explicit first-exit path sum.
    for i in range(3, 79):
        for j in range(3, 79):
            assert sum(graded(a, i, j) for a in range(j)) == cap(i, j)
            if min(i, j) >= 4:
                assert cap(i, j) == path_cap(i, j)
    assert edge3(6) == 19
    assert [graded(a, 2, 12) for a in range(5)] == [12, 8, 4, 0, 0]
    assert cap(66, 67) == CEILING
    assert OLD - CEILING == 10246617403114145017889718797201845472
    assert B - CEILING == 23884245089681960247122335497021337107
    assert choose(130, 65) < CEILING < OLD < B
    for total in (131, 132):
        rows = []
        for r in range(1, total):
            s = total - r
            elementary = choose(total, r)
            if elementary <= CEILING:
                rows.append((elementary, r))
                continue
            assert max(D // (r - 1), (N - MIN_HITS) // s) < MIN_HITS - D
            low_u = choose(total + 4, s) // (s + 1)
            low_v = choose(total + 4, r) // (r + 1)
            upper = max(low_u, low_v, cap(r, s + 1))
            assert upper <= CEILING
            rows.append((min(elementary, upper), r))
        print("all-split ceiling", total, max(rows))
    # At dimension 133 all three cases must pass; neither high-degree
    # arithmetic nor a small-degree estimate may be silently omitted.
    excluded = []
    for r in range(1, 133):
        s = 133 - r
        if choose(133, r) <= B:
            excluded.append(r)
            continue
        assert max(D // (r - 1), (N - MIN_HITS) // s) < MIN_HITS - D
        high = cap(r, s + 1)
        upper = max(choose(137, s) // (s + 1), choose(137, r) // (r + 1), high)
        if upper <= B:
            excluded.append(r)
        if 60 <= r <= 73:
            print(
                "sum-133 split",
                (r, s),
                "high-degree cap",
                high,
                "all-cases within budget",
                upper <= B,
            )
    assert [r for r in range(1, 133) if r not in excluded] == list(range(61, 73))
    assert cap(61, 73) == 162477333147076071119088873826024442582 > B
    assert cap(72, 62) == 168404321510646946755605566886795103584 > B
    print("population gain", OLD - CEILING, "; budget margin", B - CEILING)


def rref(rows, p, ncols=None):
    a = [[x % p for x in row] for row in rows]
    n = len(a[0]) if a else ncols
    assert n is not None
    pivots = []
    for col in range(n):
        found = next((k for k in range(len(pivots), len(a)) if a[k][col]), None)
        if found is None:
            continue
        h = len(pivots)
        a[h], a[found] = a[found], a[h]
        scale = pow(a[h][col], -1, p)
        a[h] = [x * scale % p for x in a[h]]
        for k in range(len(a)):
            if k != h and a[k][col]:
                scale = a[k][col]
                a[k] = [(x - scale * y) % p for x, y in zip(a[k], a[h])]
        pivots.append(col)
    return a, pivots


def kernel(rows, ncols, p):
    rows, pivots = rref(rows, p, ncols)
    answer = []
    for col in range(ncols):
        if col in pivots:
            continue
        vector = [0] * ncols
        vector[col] = 1
        for k, pivot in enumerate(pivots):
            vector[pivot] = -rows[k][col] % p
        answer.append(vector)
    return answer


def mul(f, g, p):
    result = [0] * (len(f) + len(g) - 1)
    for i, x in enumerate(f):
        for j, y in enumerate(g):
            result[i + j] = (result[i + j] + x * y) % p
    return result


def value(f, x, p):
    result = 0
    for c in reversed(f):
        result = (result * x + c) % p
    return result


def monomials(exponents):
    exponents = list(exponents)
    return [[int(k == d) for k in range(max(exponents) + 1)] for d in exponents]


def cut(space, points, p):
    coefficients = kernel([[value(f, x, p) for f in space] for x in points], len(space), p)
    return [
        [sum(c * f[d] for c, f in zip(v, space)) % p for d in range(len(space[0]))]
        for v in coefficients
    ]


def tensor_dim(a, u, v, p):
    """Nullity on orbit-sum symmetric tensors, with no factorial division."""
    if a == 0:
        return len(v)
    source = list(combinations_with_replacement(range(len(u)), a))
    target = list(combinations_with_replacement(range(len(u)), a - 1))
    target_index = {indices: k for k, indices in enumerate(target)}
    degree_size = len(u[0]) + len(v[0]) - 1
    columns = len(source) * len(v)
    matrix = [[0] * columns for _ in range(len(target) * degree_size)]
    products = [[mul(f, g, p) for g in v] for f in u]
    for k, indices in enumerate(source):
        for t in set(indices):
            tail = list(indices)
            tail.remove(t)
            start = target_index[tuple(tail)] * degree_size
            for ell in range(len(v)):
                for d, coefficient in enumerate(products[t][ell]):
                    matrix[start + d][k * len(v) + ell] = coefficient
    return columns - len(rref(matrix, p, columns)[1])


def jet_matrix(space, points, orders, p):
    return [
        [sum(choose(d, h) * f[d] * pow(x, d - h, p) for d in range(h, len(f))) % p for f in space]
        for x, order in zip(points, orders)
        for h in range(order)
    ]


def matrix_regressions():
    checks = 0
    # This family attains (j-a*q)_+: u0=X^q+1, u1=1, E=polys<j.
    # It tests the exact diagonal matrix independently of the proof by
    # divisibility, also in characteristics where factorial division fails.
    for p in (2, 3, 101, 1009, BLS):
        for q in (1, 2, 4):
            u = [[1] + [0] * (q - 1) + [1], [1] + [0] * q]
            for j in (3, 6, 9, 12):
                v = monomials(range(j))
                for a in range(1, 5):
                    actual = tensor_dim(a, u, v, p)
                    assert actual == max(0, j - a * q), (p, q, j, a, actual)
                    checks += 1
    # Actual independent cuts of sparse high-degree parents. These fixed
    # specializations check the formula; genericity is proved in the note.
    for p in (1009, 1000003, BLS):
        up = monomials([0] + list(range(4, 10)))  # dim 7, degree 9
        vp = monomials([0] + list(range(5, 17)))  # dim 13, degree 16
        for j in range(3, 13):
            u = cut(up, [1, 2, 3, 4, 5], p)
            v = cut(vp, list(range(20, 20 + 13 - j)), p)
            assert len(u) == 2 and len(v) == j
            for a in range(1, 5):
                actual = tensor_dim(a, u, v, p)
                assert actual <= max(0, j - 4 * a), (p, j, a, actual)
                checks += 1
        # Generic Hermite ranks at these concrete points, including the
        # independent simple cuts and multiplicity-a denominator roots.
        for a in (1, 2, 3):
            points = [20, 21, 22] + [41, 43, 47, 53]
            orders = [1, 1, 1] + [a] * 4
            assert len(rref(jet_matrix(vp, points, orders, p), p)[1]) == min(13, 3 + 4 * a)
            checks += 1
    # Genericity cannot be replaced by arbitrary points.
    nongeneric = jet_matrix(monomials([0, 2, 4]), [1, 1008], [1, 1], 1009)
    assert len(rref(nongeneric, 1009)[1]) == 1 < 2
    # The degree<char assumption cannot be dropped from generic jet rank.
    assert len(rref(jet_matrix(monomials([0, 3]), [2], [2], 3), 3)[1]) == 1 < 2
    print("exact tensor/Hermite matrix checks", checks, "; two negative controls retained")


def growth_three_obstruction():
    # Three rich zero sets in a rank-three restriction need not share a
    # point, even when the fibre has fewer than 2g points. This is a local
    # linear-algebra obstruction, NOT a production agreement list.
    p = 101
    constant = [1, 1, 1]
    sections = [[1, 0, 0], [0, 1, 0], [0, 0, 1]]
    zero_sets = [{i for i, c in enumerate(v) if c == 0} for v in sections]
    assert len(rref([constant] + sections, p)[1]) == 3
    assert all(len(s) == 2 for s in zero_sets)
    assert all(zero_sets[i] & zero_sets[j] for i in range(3) for j in range(i))
    assert not set.intersection(*zero_sets)
    assert 3 < 2 * 2
    print("growth-three common-zero extension fails: three-point rank-three model")


def main():
    if not __debug__:
        raise SystemExit("Run with assertions enabled")
    arithmetic()
    matrix_regressions()
    growth_three_obstruction()
    print("PASS: multiplicity bounds, production arithmetic, and exact controls")


if __name__ == "__main__":
    main()
