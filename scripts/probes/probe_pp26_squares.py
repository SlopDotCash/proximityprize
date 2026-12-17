"""Exact graded secant bounds and Schur-square hypothesis regressions.

Standalone; Python standard library only. No floating-point arithmetic,
network access, numerical genericity claim, or production-list enumeration.
"""

import argparse
from functools import cache
from itertools import combinations_with_replacement
from math import comb

N = 2**30
D = 2**29 - 1
A = 549453955
BLS = 52435875175126190479447740508185965837690552500527637822603658699938581184513
B = BLS // 2**128
OLD_CAP = 152338837105796110652869396330325928600
CAP = 140457559935390841199589537827082032850


def lower_product(i, j):
    """The two pencil bounds and the three concavity corners, propagated."""
    assert min(i, j) >= 1
    if min(i, j) == 1:
        return max(i, j)
    if i == 2:
        return j + min(j, 4)
    if j == 2:
        return i + min(i, 5)
    return 8 if (i, j) == (3, 3) else i + j + 3


@cache
def grade(i, j, a):
    """Upper bound for dim W_a on independently shortened spaces."""
    assert min(i, j) >= 1 and a >= 0
    if a == 0:
        return j
    if i == 1 or a >= j:
        return 0
    if a == 1:
        return i * j - lower_product(i, j)
    if i == 2:
        return max(0, j - 4 - a + 1)
    return grade(i - 1, j, a) + grade(i, j - 1, a - 1)


def population(i, j):
    return sum(grade(i, j, a) for a in range(j))


def independent_table(limit):
    """Bottom-up polynomial recurrence, independently of the cached evaluator."""
    table = {}
    for i in range(1, limit + 1):
        for j in range(1, limit + 1):
            coeffs = [j] + [0] * (j - 1)
            if i > 1 and j > 1:
                coeffs[1] = i * j - lower_product(i, j)
                for a in range(2, j):
                    if i == 2:
                        coeffs[a] = max(0, j - 3 - a)
                    else:
                        left = table[i - 1, j]
                        below = table[i, j - 1]
                        coeffs[a] = left[a] + below[a - 1]
            assert coeffs == [grade(i, j, a) for a in range(j)]
            table[i, j] = coeffs
    return table


def arithmetic():
    assert (N - A, A - D) == (524287869, 12583044)
    assert B == 154095187621958656428822154526901524485
    assert comb(130, 65) < CAP < OLD_CAP < B
    table = independent_table(75)
    assert sum(table[66, 67]) == CAP
    for total in (131, 132):
        eligible = [r for r in range(total + 1) if comb(total, r) > CAP]
        assert eligible == list(range(62, 70) if total == 131 else range(58, 75))
        rows = []
        for r in eligible:
            s = total - r
            assert D // (r - 1) < A - D
            assert (N - A) // s < A - D
            low_u = comb(total + 4, s) // (s + 1)
            low_v = comb(total + 4, r) // (r + 1)
            high = population(r, s + 1)
            assert max(low_u, low_v, high) <= CAP
            rows.append((low_u, low_v, high))
        print('sum', total, 'low-U, low-V, graded maxima', tuple(map(max, zip(*rows))))
    assert OLD_CAP - CAP == 11881277170405269453279858503243895750
    assert B - CAP == 13637627686567815229232616699819491635
    # At sum 133 inverse-square classification excludes square dimension <=2m.
    eligible = [r for r in range(134) if comb(133, r) > B]
    assert eligible == list(range(57, 77))
    for r in eligible:
        s = 133 - r
        assert max(D // (r - 1), (N - A) // s) < A - D
        assert comb(136, s) // (s + 1) < B  # d_U <= r
        assert comb(135, r) // (r + 1) < B  # d_V <= s+1
    print('population cap', CAP, 'gain', OLD_CAP - CAP, 'budget margin', B - CAP)
    print('sum-133 small-square exclusions: all 20 eligible splits')


def echelon(rows, p):
    pivots = {}
    width = None
    for row in rows:
        v = [x % p for x in row]
        if width is None:
            width = len(v)
        assert len(v) == width
        for i in sorted(pivots):
            c = v[i]
            if c:
                v = [(a - c * b) % p for a, b in zip(v, pivots[i])]
        if any(v):
            i = next(i for i, x in enumerate(v) if x)
            inverse = pow(v[i], -1, p)
            pivots[i] = [x * inverse % p for x in v]
    return pivots


def rank(rows, p):
    return len(echelon(rows, p))


def nullspace(rows, width, p):
    pivots = echelon(rows, p)
    result = []
    for free in range(width):
        if free in pivots:
            continue
        v = [0] * width
        v[free] = 1
        for i in sorted(pivots, reverse=True):
            v[i] = -sum(a * b for a, b in zip(pivots[i], v)) % p
        result.append(v)
    return result


def multiply(a, b, p):
    result = [0] * (len(a) + len(b) - 1)
    for i, x in enumerate(a):
        for j, y in enumerate(b):
            result[i + j] = (result[i + j] + x * y) % p
    return result


def evaluate(a, x, p):
    result = 0
    for y in reversed(a):
        result = (result * x + y) % p
    return result


def locator(roots, p):
    result = [1]
    for x in roots:
        result = multiply(result, [-x % p, 1], p)
    return result


def product_rank(u, v, p):
    products = [multiply(a, b, p) for a in u for b in v]
    coefficient_rank = rank(products, p)
    # An independent Vandermonde realization of the very same exact rank.
    length = len(products[0])
    assert length < p
    assert rank(([evaluate(a, x, p) for x in range(length)] for a in products), p) == coefficient_rank
    return coefficient_rank


def shorten(m, defect, dimension, points, p):
    """Shorten <1,X^(defect+1),...,X^(m+defect-1)> and divide its point factors."""
    exponents = [0] + list(range(defect + 1, m + defect))
    selected = list(points)[:m - dimension]
    assert len(selected) == m - dimension and len(set(selected)) == len(selected)
    kernel = nullspace([[pow(x, e, p) for e in exponents] for x in selected], m, p)
    assert len(kernel) == dimension
    result = []
    for vector in kernel:
        polynomial = [0] * (m + defect)
        for exponent, coefficient in zip(exponents, vector):
            polynomial[exponent] = coefficient
        for x in selected:
            quotient = [0] * (len(polynomial) - 1)
            quotient[-1] = polynomial[-1]
            for d in range(len(quotient) - 2, -1, -1):
                quotient[d] = (polynomial[d + 1] + x * quotient[d + 1]) % p
            assert (polynomial[0] + x * quotient[0]) % p == 0
            polynomial = quotient
        result.append(polynomial)
    return result


def tensor_dimension(u, v, a, p):
    """Kernel of first diagonal substitution on symmetric invariant tensors.

    An orbit-sum basis has coefficient one for each choice of the first
    factor, not its multiplicity. No division by a factorial is used.
    """
    if a == 0:
        return len(v)
    i = len(u)
    monomials = list(combinations_with_replacement(range(i), a))
    smaller = list(combinations_with_replacement(range(i), a - 1))
    index = {m: k for k, m in enumerate(smaller)}
    length = len(u[0]) + len(v[0]) - 1
    columns = []
    for monomial in monomials:
        for polynomial in v:
            column = [0] * (len(smaller) * length)
            for h in set(monomial):
                rest = list(monomial)
                rest.remove(h)
                offset = index[tuple(rest)] * length
                column[offset:offset + length] = multiply(u[h], polynomial, p)
            columns.append(column)
    return len(columns) - rank(columns, p)


def saturated_products():
    # Fixed exact specializations; generic sharpness is proved separately in the note.
    expected = {(3, 3): (8, [3, 1, 0]), (3, 4): (10, [4, 2, 1, 0]),
                (4, 3): (10, [3, 2, 0]), (4, 4): (11, [4, 5, 3, 0]),
                (3, 5): (11, [5, 4, 2, 1])}
    count = 0
    for p in (1009, 1000003, BLS):
        for i in range(2, 6):
            for j in range(2, 7):
                u = shorten(7, 3, i, range(1, 8), p)
                v = shorten(8, 4, j, range(101, 109), p)
                actual = product_rank(u, v, p)
                assert actual >= lower_product(i, j)
                dimensions = [tensor_dimension(u, v, a, p) for a in range(min(j, 4))]
                assert all(value <= grade(i, j, a) for a, value in enumerate(dimensions))
                if (i, j) in expected:
                    assert (actual, dimensions) == expected[i, j]
                count += 1
        whole_u = shorten(7, 3, 7, (), p)
        whole_v = shorten(8, 4, 8, (), p)
        assert product_rank(whole_u, whole_u, p) == 16
        assert product_rank(whole_v, whole_v, p) == 19
        # Combinatorial genus one is also possible on a rational function field.
        cusp = shorten(7, 1, 7, (), p)
        assert product_rank(cusp, cusp, p) == 14
        u = shorten(7, 1, 3, range(1, 8), p)
        v = shorten(8, 1, 4, range(101, 109), p)
        assert product_rank(u, v, p) == 7
    print('independently shortened exact rank/tensor checks', count, 'over three primes')


def agreement_failure():
    """Actual smooth-grid RS agreements with dim U^2=2 dim U but U not MDS."""
    p = 97
    grid = sorted(pow(28, j, p) for j in range(32))
    assert len(set(grid)) == 32 and pow(28, 32, p) == 1
    supports = (
        (8, 12, 18, 19, 30, 51, 67, 77),
        (1, 18, 19, 22, 28, 63, 64, 77),
        (18, 20, 30, 45, 50, 52, 70, 77),
        (20, 28, 30, 45, 47, 69, 79, 96),
        (18, 27, 28, 52, 70, 77, 78, 79),
        (18, 20, 34, 42, 51, 69, 85, 89),
        (1, 18, 30, 33, 34, 46, 63, 67),
        (27, 30, 34, 42, 45, 52, 75, 89),
    )
    messages, locators, errors = [], [], []
    for support in supports:
        assert set(support) <= set(grid)
        polynomial = locator(support, p)
        assert polynomial[1] == 0
        message = [-x % p for x in polynomial[:-1]]  # X^8 - polynomial
        values = [evaluate(message, x, p) for x in grid]
        error = [(pow(x, 8, p) - z) % p for x, z in zip(grid, values)]
        assert tuple(x for x, z in zip(grid, error) if z == 0) == support
        complementary = locator([x for x in grid if x not in support], p)
        locators.append([evaluate(complementary, x, p) for x in grid])
        errors.append(error)
        messages.append(message)
    assert len(set(map(tuple, messages))) == 8
    for i in range(8):
        for j in range(8):
            crossing = sum(a * b % p != 0 for a, b in zip(errors[i], locators[j]))
            assert crossing == 0 if i == j else crossing >= 1
    differences = [[(a - b) % p for a, b in zip(f, messages[0])] for f in messages[1:]]
    u = list(echelon(differences, p).values())
    assert len(u) == 7 and all(row[1] == 0 for row in u)
    assert product_rank(u, u, p) == 14
    # Degree root bounds make these explicit weights exact minimum distances.
    seven = locator((1, 8, 12, 18, 19, 63, 77), p)
    assert seven[1] == 0 and rank(u + [seven], p) == 7
    assert sum(evaluate(seven, x, p) != 0 for x in grid) == 25
    pairs = [x for x in grid if x < (-x % p)][:7]
    fourteen = locator(pairs + [-x % p for x in pairs], p)
    square = [multiply(a, b, p) for a in u for b in u]
    assert rank(square + [fourteen], p) == 14
    assert sum(evaluate(fourteen, x, p) != 0 for x in grid) == 18
    print('actual F_97 mu_32 list: 8 messages, 8 hits, dim U=7, dim U^2=14')
    print('exact minimum distances U=25 and U^2=18; MDS would require 26 and 19')


def main():
    argparse.ArgumentParser(description=__doc__, allow_abbrev=False).parse_args()
    if not __debug__:
        raise SystemExit('Run with assertions enabled')
    arithmetic()
    saturated_products()
    agreement_failure()
    print('all exact regressions passed')


if __name__ == '__main__':
    main()
