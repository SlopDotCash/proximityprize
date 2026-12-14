"""Exact rank and coefficient checks for reciprocal-top.md."""

if __name__ == "__main__":
    import sys as _sys
    if len(_sys.argv) > 1:
        _sys.exit("usage: reciprocal_top.py")


from collections import Counter
from fractions import Fraction as F
from functools import cache
from itertools import combinations_with_replacement, permutations
from math import ceil, comb, prod

if __package__:
    from .all_order_rank import costs, exps, factors, wt
else:
    from all_order_rank import costs, exps, factors, wt


# Monomials are tuples of positive slot numbers in increasing order.
def multiply(left, right):
    result = Counter()
    for a, x in left.items():
        for b, y in right.items():
            result[tuple(sorted(a + b))] += x * y
    return {a: x for a, x in result.items() if x}


@cache
def reciprocal(i):
    if i == 0:
        return {(): 1}
    result = Counter()
    for j in range(1, i + 1):
        result.subtract(multiply({(j,): 1}, reciprocal(i - j)))
    return {a: x for a, x in result.items() if x}


@cache
def inverse_product(indices):
    result = {(): 1}
    for i in indices:
        result = multiply(result, reciprocal(i))
    return result


@cache
def parts(weight, s, length):
    return tuple(
        p
        for size in range((weight + s - 1) // s, min(length, weight) + 1)
        for p in combinations_with_replacement(range(1, s + 1), size)
        if sum(p) == weight
    )


def generators(s, W, c, ell, b):
    for i in range(max(0, W - s * b), min(s * ell, W) + 1):
        for left in parts(i, s, ell):
            for right in parts(W - i, s, b):
                if left.count(s) + right.count(s) <= c:
                    yield multiply({left: 1}, inverse_product(right))


def determinant(rows, cols, inverse):
    result = Counter()
    for perm in permutations(cols):
        indices = tuple(j - i for i, j in zip(rows, perm, strict=True))
        if min(indices) < 0:
            continue
        term = tuple(sorted(i for i in indices if i))
        poly = inverse_product(term) if inverse else {term: 1}
        if sum(x > y for j, x in enumerate(perm) for y in perm[j + 1 :]) % 2:
            result.subtract(poly)
        else:
            result.update(poly)
    return {a: x for a, x in result.items() if x}


@cache
def jacobi_trudi(shape):
    cols = tuple(range(1, len(shape) + 1))
    rows = tuple(i - a for i, a in zip(cols, shape, strict=True))
    whole = range(1 - shape[0], len(shape) + 1)
    poly = determinant(rows, cols, False)
    dual = determinant(
        [i for i in whole if i not in cols], [i for i in whole if i not in rows], True
    )
    assert poly == {a: (-1) ** sum(shape) * x for a, x in dual.items()}
    return poly


@cache
def compressed(s, W, c, ell, b, t):
    """Top parts of the new pivots in the band with upper endpoint W."""
    M = W - ell
    result = []
    for e in exps(W, s):
        if wt(e) < W - b:
            continue
        data = costs(e, W, M, c)
        if data is None or data[0] > t:
            continue
        lower = costs(e, W - 1, M, c) if ell else None
        if lower and lower[0] <= t:
            continue
        shapes, free = factors(e, t, W, M, c)
        poly = {tuple(sorted(free)): 1}
        for shape in shapes:
            poly = multiply(poly, jacobi_trudi(shape))
        assert poly and all(
            sum(a) == W and len(a) <= t and a.count(s) <= c for a in poly
        )
        result.append(poly)
    return result


def eliminate(rows):
    """Ordered exact pivots. Each division must be valid also in sponsor fields."""
    pivots = {}
    for raw in rows:
        row = {i: F(v) for i, v in raw.items() if v}
        while row:
            i = min(row, key=lambda a: (len(a), a))
            x = row[i]
            if i not in pivots:
                assert max(abs(x.numerator), x.denominator) < 10**70
                pivots[i] = {j: v / x for j, v in row.items()}
                break
            for j, y in pivots[i].items():
                row[j] = row.get(j, 0) - x * y
                if not row[j]:
                    del row[j]
    return pivots


def profile(s, W, c, ell, b, t):
    rows = compressed(s, W, c, ell, b, t)
    pivots = eliminate(rows)
    assert len(pivots) == len(rows)
    return Counter(map(len, pivots))


def unrestricted(s, W, ell, b):
    pivots = eliminate(compressed(s, W, 2, ell, b, W))
    dims = Counter(map(len, pivots))
    assert dims.total() == len(compressed(s, W, 2, ell, b, W))
    # Check equality of subspaces in the stated orientation and flag dimensions
    # in the reverse one. Reciprocity need not fix individual monomials.
    direct = list(generators(s, W, 2, ell, b))
    assert Counter(map(len, eliminate(direct))) == dims
    assert len(eliminate([*pivots.values(), *direct])) == len(pivots)
    if b != ell:
        assert Counter(map(len, eliminate(generators(s, W, 2, b, ell)))) == dims
    return max(dims)


def contact(s):
    W = 3 * s
    expected = {
        4: (4, 5, 6),
        5: (5, 7, 9),
        6: (6, 9, 12, 12 if s == 4 else 14),
        7: (7, 10, 12, 12) if s == 4 else (7, 11, 15, 15),
    }
    if s == 4:
        expected[8] = (8, 11, 12, 12, 12)
    table = {}
    for total, row in expected.items():
        for b, target in enumerate(row):
            ell = total - b
            length = unrestricted(s, W, ell, b)
            assert length == target
            table[ell, b] = table[b, ell] = length
        print("order, total, maximum minimum lengths", s, total, row)
    for num, den, target in [
        (2, 1, [4, 4, 4, 5, 5, 5, 6, 6, 6, 6, 6, 7]),
        (15, 7, [28, 29, 30, 36, 37, 37, 44, 44, 44, 45, 45, 51]),
        (5, 2, [8, 9, 10, 11, 12, 12, 14, 14, 14, 15, 15, 16]),
    ]:
        values = [
            min(den * ell + (num - den) * b for (ell, b), v in table.items() if v >= r)
            for r in range(4, W + 1)
        ]
        assert num >= 2 * den and max(values) <= den * (1 + max(expected))
        assert values == target[: W - 3]
        print("order, slope, scaled costs", s, F(num, den), values)
    assert [b for b in range(5) if table[4 - b, b] >= 6] == [2]
    if s == 4:
        A = 474369421
        for r in range(8, 13):
            old = F(7 * r - (36 if r < 10 else 43), 7)
            assert ceil(A * old) - ceil(A * (old - F(1, 7))) == 67767060


def direct_ranks(s, t):
    """Use every low binomial row, with no compressed-set restriction."""
    W = 3 * s
    band = [e for e in exps(W, s) if e[-1] <= 2 and sum(e) <= t and W - 2 <= wt(e)]
    lower = [e for e in band if wt(e) < W]
    upper = [e for e in band if wt(e) == W and sum(e) >= 6]
    rows = list(exps(W - 3, s))

    def columns(indices):
        for e in indices:
            tails = [sum(e[i:]) for i in range(s)]
            yield {
                a: prod(comb(x, y) for x, y in zip(tails, a, strict=True)) for a in rows
            }

    low = len(eliminate(columns(lower)))
    full = len(eliminate(columns(lower + upper)))
    return low, full, len(upper), low + len(upper) - full


def finite_degrees():
    boundary = {
        (4, 8): (44, 60, 16, 0),
        (4, 9): (47, 65, 19, 1),
        (5, 10): (116, 170, 54, 0),
        (5, 11): (121, 178, 59, 2),
    }
    for s, expected in [
        (4, [0, 0, 0, 1, 3, 3, 3]),
        (5, [0, 0, 0, 0, 0, 2, 4, 4, 4, 4]),
    ]:
        W = 3 * s
        for t, defect in enumerate(expected, 6):
            dims = profile(s, W, 2, 2, 2, t)
            assert sum(v for i, v in dims.items() if i >= 6) == defect
            if (s, t) in boundary:
                actual = direct_ranks(s, t)
                assert actual == boundary[s, t] and actual[-1] == defect
                print("original binomial matrix", s, t, actual)
        print("order, defects from t=6", s, expected)


@cache
def signed_column(a):
    """Expand V^a directly in H after setting H_0=1."""
    result = {(): 1}
    for i in a:
        result = multiply(result, {(): 1, **{(j,): (-1) ** j for j in range(1, i + 1)}})
    assert {m: x for m, x in result.items() if sum(m) == sum(a)} == {a: (-1) ** sum(a)}
    return result


def coefficient_tests():
    tests = {
        5: (4, {(1, 2, 3, 3, 3): 1, (2, 2, 2, 3, 3): -2}),
        6: (4, {(1, 1, 1, 1, 4, 4): 1, (2,) * 6: -1}),
        9: (5, {(1,) * 7 + (2, 3): 5, (1,) * 6 + (2, 2, 2): 3}),
    }
    for r, (total, functional) in tests.items():
        assert all(len(a) == r and sum(a) == 12 for a in functional)
        for b in range(total + 1):
            ell = total - b
            piv = eliminate(compressed(4, 12, 2, ell, b, 12))
            for a, row in piv.items():
                if len(a) >= r:
                    assert sum(v * row.get(i, 0) for i, v in functional.items()) == 0
            # Appending the actual signed coefficient functional to the low
            # projection must leave its rank unchanged.
            columns = []
            augmented = []
            top = 0
            for w in range(12 - ell, 13):
                for a in parts(w, 4, 12):
                    if a.count(4) > 2 or (w == 12 and len(a) < r):
                        continue
                    top += int(w == 12)
                    image = signed_column(a)
                    col = {m: x for m, x in image.items() if sum(m) < 12 - b}
                    columns.append(col)
                    value = sum(v * image.get(i, 0) for i, v in functional.items())
                    augmented.append({**col, (-1,): value})
            assert len(eliminate(columns)) == len(eliminate(augmented))
            if r == 6 and b == 2:
                assert top == 23 and len(piv) == 12
                assert sum(a.count(4) <= 2 for a in parts(12, 4, 12)) == 33
                verify_six(piv)
        print("signed functional", r, functional)


def verify_six(piv):
    keys = [a for a in parts(12, 4, 6) if len(a) == 6 and a.count(4) <= 2]
    expected = [
        (0, -2, 2, 4, -3, -2, 0),
        (0, 0, 0, -10, 10, 5, 0),
        (-1, 0, 4, 0, 0, -3, -1),
    ]
    rows = [
        {m: x for m, x in row.items() if len(m) == 6}
        for a, row in piv.items()
        if len(a) >= 6
    ]
    basis = [dict(zip(keys, v, strict=True)) for v in expected]
    assert len(keys) == 7 and len(rows) == 3
    assert (
        len(eliminate(basis))
        == len(eliminate(rows))
        == len(eliminate(rows + basis))
        == 3
    )
    print("length-six coordinates", keys)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled")
    for order in (4, 5):
        contact(order)
    finite_degrees()
    coefficient_tests()
