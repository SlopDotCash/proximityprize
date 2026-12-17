"""Exact degree-resolved diagonal contraction and tensor-rank regressions.

Only Python's standard library is used. No floating point, sampling-based
upper bound, external solver, or imported campaign certificate is used.
"""

import argparse
from functools import cache
from itertools import combinations, combinations_with_replacement
from math import comb
from random import Random

N = 2**30
D = N // 2 - 1
A = 549453955
MIN_HITS = 546457892
BLS = 52435875175126190479447740508185965837690552500527637822603658699938581184513
B = BLS // 2**128


def choose(n, k):
    return comb(n, k) if 0 <= k <= n else 0


def rank_floor(i, j):
    """Written secant/concavity lemma; this function is not its proof."""
    assert i >= 1 and j >= 1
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
    """Upper bound for dim W_a, preserving degree at every contraction."""
    if a == 0:
        return j
    if a >= j or i == 1:
        return 0
    if a == 1:
        return i * j - rank_floor(i, j)
    out = graded(a, i - 1, j) + graded(a - 1, i, j - 1)
    if i == 2:
        out = min(out, max(0, j - a - 3))
    return out


def edge3(j):
    assert j >= 3
    return 1 + choose(j, 2) + choose(j - 2, 3)


def edge_other(i):
    assert i >= 4
    return 2 * i - 3 + choose(i - 4, 2)


@cache
def cap(i, j):
    assert i >= 3 and j >= 3
    if i == 3:
        return edge3(j)
    if j == 3:
        return edge_other(i)
    return cap(i - 1, j) + cap(i, j - 1)


def path_cap(i, j):
    """Independent first-exit path sum for the two degree-resolved edges."""
    assert min(i, j) >= 4
    return sum(choose(i - 4 + j - y, i - 4) * edge3(y)
               for y in range(4, j + 1)) + sum(
        choose(i - x + j - 4, j - 4) * edge_other(x)
        for x in range(4, i + 1))


def closed_cap(i, j):
    """Five-binomial expression; also proved to satisfy Pascal in Lean."""
    x, y = i - 3, j - 3
    assert min(x, y) >= 0
    n = x + y
    return (4 * choose(n, x) + choose(n + 1, y + 2) +
            3 * choose(n, x + 1) + 2 * choose(n, x + 2) + choose(n, x + 3))


@cache
def old_cap(i, j):
    """The previous total-size recurrence, independently reproduced."""
    if min(i, j) == 1:
        return j
    if j == 2:
        return 2 + max(0, i - 5)
    if i == 2:
        return j + choose(1 + max(0, j - 4), 2)
    if (i, j) == (3, 3):
        return 4
    if (i, j) == (3, 4):
        return 7
    return old_cap(i - 1, j) + old_cap(i, j - 1)


def arithmetic():
    assert B == 154095187621958656428822154526901524485
    assert MIN_HITS == D + D // 56 + 1 <= A
    assert choose(130, 65) < B
    for i in range(3, 79):
        for j in range(3, 79):
            assert cap(i, j) == sum(graded(a, i, j) for a in range(j))
            assert cap(i, j) == closed_cap(i, j)
            if min(i, j) >= 4:
                assert cap(i, j) == path_cap(i, j)
    for j in range(3, 79):
        for a in range(1, j):
            t = j - a
            expected = (a + 1) * (t - 3) + 2 if t >= 3 else int(t == 2)
            assert graded(a, 3, j) == expected
    for i in range(4, 79):
        assert graded(1, i, 3) == 2 * i - 6
        assert graded(2, i, 3) == choose(i - 4, 2)

    uniform = 140457559935390841199589537827082032850
    assert choose(130, 65) < uniform < B
    for total in (131, 132):
        rows = []
        for r in range(1, total):
            s = total - r
            if choose(total, r) <= uniform:
                continue
            assert max(D // (r - 1), (N - MIN_HITS) // s) < MIN_HITS - D
            low_u = choose(total + 4, s) // (s + 1)
            low_v = choose(total + 4, r) // (r + 1)
            assert max(low_u, low_v, cap(r, s + 1)) <= uniform
            rows.append(max(low_u, low_v, cap(r, s + 1)))
        print('sum', total, 'eligible maximum', max(rows))
    assert cap(66, 67) == 140457559935390841199589537827082032850

    total = 133
    eligible = [r for r in range(1, total) if choose(total, r) > B]
    assert eligible == list(range(57, 77))
    old_safe, new_safe = [], []
    for r in eligible:
        s = total - r
        assert max(D // (r - 1), (N - MIN_HITS) // s) < MIN_HITS - D
        low_u = choose(total + 4, s) // (s + 1)
        low_v = choose(total + 4, r) // (r + 1)
        if max(low_u, low_v, old_cap(r, s + 1)) <= B:
            old_safe.append(r)
        if max(low_u, low_v, cap(r, s + 1)) <= B:
            new_safe.append(r)
        if r in (60, 73):
            print('new sector', (r, s), 'small U', low_u, 'small V', low_v,
                  'old high', old_cap(r, s + 1), 'new high', cap(r, s + 1),
                  'margin', B - max(low_u, low_v, cap(r, s + 1)))
    assert old_safe == [57, 58, 59, 74, 75, 76]
    assert new_safe == [57, 58, 59, 60, 73, 74, 75, 76]
    assert cap(60, 74) == 152675511774517861051832667862599092400
    assert cap(73, 61) == 147791243809522453666053950464681636800
    assert cap(66, 68) == 279201716729445965042280074311722647250 > B
    print('sum 133 surviving message dimensions', list(range(61, 73)))
    print('balanced obstruction', cap(66, 68), '>', B)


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
        z = pow(a[h][col], -1, p)
        a[h] = [x * z % p for x in a[h]]
        for k in range(len(a)):
            if k != h and a[k][col]:
                z = a[k][col]
                a[k] = [(x - z * y) % p for x, y in zip(a[k], a[h])]
        pivots.append(col)
    return a, pivots


def kernel(rows, ncols, p):
    a, pivots = rref(rows, p, ncols)
    out = []
    for col in range(ncols):
        if col in pivots:
            continue
        v = [0] * ncols
        v[col] = 1
        for k, pivot in enumerate(pivots):
            v[pivot] = -a[k][col] % p
        out.append(v)
    return out


def mul(f, g, p):
    out = [0] * (len(f) + len(g) - 1)
    for i, x in enumerate(f):
        for j, y in enumerate(g):
            out[i + j] = (out[i + j] + x * y) % p
    return out


def value(f, x, p):
    out = 0
    for c in reversed(f):
        out = (out * x + c) % p
    return out


def monomials(degrees):
    n = max(degrees) + 1
    return [[int(k == d) for k in range(n)] for d in degrees]


def cut(space, points, p):
    ker = kernel([[value(f, x, p) for f in space] for x in points], len(space), p)
    return [[sum(c * f[d] for c, f in zip(v, space)) % p
             for d in range(len(space[0]))] for v in ker]


def tensor_dim(a, u, v, p):
    """Nullity of the first-diagonal map on genuinely symmetric tensors.

    Columns are multisets of U basis indices and one V basis index. The
    symmetric basis is the sum over DISTINCT permutations, without division.
    A column contributes u_t*v_l to each row indexed by removing one DISTINCT
    t. This is the actual diagonal map, not a factorial-normalized substitute.
    """
    if a == 0:
        return len(v)
    source = list(combinations_with_replacement(range(len(u)), a))
    target = list(combinations_with_replacement(range(len(u)), a - 1))
    target_index = {x: k for k, x in enumerate(target)}
    degree_size = len(u[0]) + len(v[0]) - 1
    columns = len(source) * len(v)
    matrix = [[0] * columns for _ in range(len(target) * degree_size)]
    products = [[mul(f, g, p) for g in v] for f in u]
    for k, indices in enumerate(source):
        for t in set(indices):
            tail = list(indices)
            tail.remove(t)
            start = target_index[tuple(tail)] * degree_size
            for l in range(len(v)):
                for d, c in enumerate(products[t][l]):
                    matrix[start + d][k * len(v) + l] = c
    return columns - len(rref(matrix, p, columns)[1])


def exact_regressions():
    tests = 0
    # Fully consecutive powers have an independently known divisibility formula.
    for p in (2, 3, 101):
        for i in range(2, 5):
            for j in range(2, 6):
                u, v = monomials(range(i)), monomials(range(j))
                dims = [tensor_dim(a, u, v, p) for a in range(j + 1)]
                expected = [max(0, j - a) * choose(i + a - 2, a)
                            for a in range(j + 1)]
                assert dims == expected, (p, i, j, dims, expected)
                assert sum(dims) == choose(i + j - 1, i)
                tests += len(dims)

    # High-degree birational systems: sparse parents containing 1 and X.
    # Specific specializations only; no field-uniform claim is inferred here.
    for p in (101, 1009, BLS):
        rng = Random(260133)
        points = rng.sample(range(1, 100), 13)
        u_parent = monomials([0, 1, 2, 3, 4, 8])
        v_parent = monomials([0, 1, 2, 3, 4, 5, 10])
        exceptions = []
        for i in range(2, 5):
            for j in range(2, 6):
                u = cut(u_parent, points[:6 - i], p)
                v = cut(v_parent, points[6:6 + 7 - j], p)
                assert len(u) == i and len(v) == j
                for a in range(min(j, 4) + 1):
                    actual = tensor_dim(a, u, v, p)
                    if actual > graded(a, i, j):
                        exceptions.append((a, i, j, actual))
                    tests += 1
        # A retained negative control: a concrete cut can specialize badly.
        # The theorem uses independent indeterminates, not arbitrary cuts.
        assert exceptions == ([(1, 4, 3, 3)] if p == 101 else [])
        if exceptions:
            print("nongeneric specialization (expected)", p, exceptions)

    # An actual 35-label RS list: n=16, degree<=5, seven marked hits.
    # This deliberately low-degree family saturates the elementary binomial
    # count and checks that the high-degree hypotheses are indispensable.
    for p in (97, 1009, BLS):
        z = next(pow(a, (p - 1) // 16, p) for a in range(2, 100)
                 if pow(pow(a, (p - 1) // 16, p), 8, p) == p - 1)
        grid = [pow(z, i, p) for i in range(16)]
        assert len(set(grid)) == 16
        roots = [pow(z, 2 * i, p) for i in range(1, 8)]
        f_rows, l_rows = [], []
        y = mul([1, 1], [0] * 6 + [1], p)
        for chosen in combinations(roots, 3):
            q = [1]
            for x in chosen:
                q = mul(q, [-x % p, 0, 1], p)
            f = mul([1, 1], [(-c + int(k == 6)) % p for k, c in enumerate(q)], p)
            locator = [-1 % p, 1]
            for x in roots:
                if x not in chosen:
                    locator = mul(locator, [-x % p, 0, 1], p)
            hits = [x for x in grid if value(y, x, p) == value(f, x, p)]
            assert len(hits) == 7
            assert all((value(locator, x, p) != 0) == (x in hits) for x in grid)
            assert all(c == 0 for c in f[6:])
            fl, yl = mul(f, locator, p), mul(y, locator, p)
            for k in range(16):
                assert sum(fl[k::16]) % p == sum(yl[k::16]) % p
            f_rows.append(f)
            l_rows.append(locator)
        assert len({tuple(f) for f in f_rows}) == 35
        assert len(rref(f_rows, p)[1]) == 3
        assert len(rref(l_rows, p)[1]) == 5
        u = [mul([1, 1], f, p) for f in monomials([0, 2, 4])]
        v = [mul([-1 % p, 1], f, p) for f in monomials([0, 2, 4, 6, 8])]
        dims = [tensor_dim(a, u, v, p) for a in range(6)]
        assert dims == [5, 8, 9, 8, 5, 0] and sum(dims) == 35
        tests += len(dims)
    print('exact tensor nullity checks', tests, '; actual RS labels checked', 3 * 35)


def main():
    parser = argparse.ArgumentParser(description=__doc__, allow_abbrev=False)
    parser.add_argument('--arithmetic-only', action='store_true')
    args = parser.parse_args()
    if not __debug__:
        raise SystemExit('Run with assertions enabled')
    arithmetic()
    if not args.arithmetic_only:
        exact_regressions()
    print('PASS: exact arithmetic and all requested regressions')


if __name__ == '__main__':
    main()
