"""Exact rank-profile and bounded-pencil-chain certificates.

Standard library only. Integer optimization is certified by propagation of
integer inequalities followed by a feasible matching profile, not a floating
point solver. Finite-field tests are regressions, not generic-rank proofs.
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
E = N - A
G = A - D
BLS = 52435875175126190479447740508185965837690552500527637822603658699938581184513
B = BLS // 2**128
LOW = 134472980553324947653270347118912322850
HIGH = 144734603289704124075976236970478380415


def choose(n, k):
    return comb(n, k) if 0 <= k <= n else 0


def extremal_lengths(m, minimum_chains, maximum_length):
    """Majorization maximum among partitions with at least this many parts."""
    assert minimum_chains <= m <= minimum_chains * maximum_length
    remaining = m - minimum_chains
    lengths = []
    for _ in range(minimum_chains):
        extra = min(remaining, maximum_length - 1)
        lengths.append(1 + extra)
        remaining -= extra
    assert remaining == 0
    return tuple(lengths)


def chain_dimension(lengths, a):
    return sum(max(0, length - a) for length in lengths)


def partitions(n, largest=None):
    if n == 0:
        yield ()
        return
    for first in range(min(n, largest if largest is not None else n), 0, -1):
        for tail in partitions(n - first, first):
            yield (first,) + tail


def chain_optimization_checks():
    comparisons = 0
    for m in range(1, 17):
        candidates = list(partitions(m))
        for cap in range(1, min(m, 8) + 1):
            for delta in range(1, m + 1):
                if m > delta * cap:
                    continue
                top = extremal_lengths(m, delta, cap)
                feasible = [p for p in candidates if len(p) >= delta and p[0] <= cap]
                for a in range(cap + 1):
                    assert max(chain_dimension(p, a) for p in feasible) == chain_dimension(top, a)
                    comparisons += 1
                # Equality in every degree recovers the partition, by differences.
                target = [chain_dimension(top, a) for a in range(cap + 1)]
                assert [
                    p for p in feasible if [chain_dimension(p, a) for a in range(cap + 1)] == target
                ] == [top]
    print("exhaustive partition/degree maxima", comparisons)


def constraints(r, m):
    """Every constraint is a list of coefficients with sum >= rhs."""
    result = []
    for i in range(1, r + 1):
        for j in range(1, m + 1):
            if i < r:
                result.append((((1, i + 1, j), (-1, i, j)), 1))
            if j < m:
                result.append((((1, i, j + 1), (-1, i, j)), 1))
            if 1 < i < r:
                result.append((((2, i, j), (-1, i - 1, j), (-1, i + 1, j)), 0))
            if 1 < j < m:
                result.append((((2, i, j), (-1, i, j - 1), (-1, i, j + 1)), 0))
    return result


def optimal_rank_profile(r, m, p, q, rank33=9):
    """Exact interval consequences, with a matching feasible minimum checked.

    This does not assert that arbitrary input parameters always have a
    pointwise minimum. It certifies that property when the final check passes.
    """
    lower = [[0] * (m + 1) for _ in range(r + 1)]
    upper = [[i * j for j in range(m + 1)] for i in range(r + 1)]
    for i in range(1, r + 1):
        for j in range(1, m + 1):
            lower[i][j] = i + j - 1
            if i == 2:
                lower[i][j] = max(lower[i][j], j + min(j, p))
            if j == 2:
                lower[i][j] = max(lower[i][j], i + min(i, q))
    lower[3][3] = max(lower[3][3], rank33)
    rules = constraints(r, m)
    while True:
        changes = 0
        for terms, rhs in rules:
            for coefficient, i, j in terms:
                other_maximum = sum(
                    c * (upper[x][y] if c > 0 else lower[x][y])
                    for c, x, y in terms
                    if (x, y) != (i, j)
                )
                needed = rhs - other_maximum
                if coefficient > 0:
                    bound = -((-needed) // coefficient)
                    if bound > lower[i][j]:
                        lower[i][j] = bound
                        changes += 1
                else:
                    bound = needed // coefficient
                    if bound < upper[i][j]:
                        upper[i][j] = bound
                        changes += 1
                assert lower[i][j] <= upper[i][j]
        if not changes:
            break
    # Feasibility proves simultaneous optimality, not just local lower bounds.
    assert all(sum(c * lower[i][j] for c, i, j in terms) >= rhs for terms, rhs in rules)
    return lower


def explicit_rank(i, j, mode):
    if min(i, j) == 1:
        return i + j - 1
    if i == 2:
        return j + min(j, 6 if mode == "low" else 4)
    if j == 2:
        return i + min(i, 6)
    if (i, j) == (3, 3):
        return 9
    if i == 3 and mode == "high":
        return j + 6
    return i + j + 4


def graded_bound(rank, lengths, r, m):
    @cache
    def w(a, i, j):
        if a == 0:
            return j
        if a >= j or i == 1:
            return 0
        if a == 1:
            return i * j - rank[i][j]
        out = w(a, i - 1, j) + w(a - 1, i, j - 1)
        if i == 2:
            out = min(out, max(0, chain_dimension(lengths, a) - (m - j)))
        return out

    return w


def pencil_total(j, lengths, m):
    return j + sum(max(0, chain_dimension(lengths, a) - (m - j)) for a in range(1, max(lengths)))


def path_cap(i, j, lengths, m, mode):
    """First-exit paths from the pencil edges, minus degree-one defects."""
    assert i >= 4 and j >= 5
    boundary = sum(
        choose(i - 3 + j - y, i - 3) * pencil_total(y, lengths, m) for y in range(3, j + 1)
    ) + sum(choose(i - x + j - 3, j - 3) * (2 + max(0, x - 6)) for x in range(3, i + 1))
    if mode == "high":
        defect = choose(i + j - 5, i - 2) + 2 * choose(i + j - 6, i - 3)
    else:
        defect = (
            2 * choose(i + j - 6, i - 3)
            + 2 * choose(i + j - 7, i - 3)
            + choose(i + j - 8, i - 3)
            + choose(i + j - 7, i - 4)
        )
    assert boundary >= defect
    return boundary - defect


def sector_checks():
    assert (N, D, E, G, B) == (
        1073741824,
        536870911,
        524287869,
        12583044,
        154095187621958656428822154526901524485,
    )
    r, s, m = 61, 72, 73
    assert A // G == 43 and E // G == 41
    assert D // (r - 1) < G and E // s < G
    # Low-growth fibres: delta <= 2 implies height <= E/36 < 2G.
    assert E // ((m - 1) // 2) < 2 * G < A
    assert choose(135, r) < (r + 1 - 43) * (B + 1)
    # Low-degree alternatives and the additional short-pencil exception.
    small_u = choose(137, s) // (s + 1)
    small_v = choose(138, r) // (r + 1)
    assert max(small_u, small_v) <= B
    assert choose(138, r) < (r + 1) * (B + 1)
    print("small series caps", small_u, small_v)
    outputs = {}
    for mode, p, lengths, expected in (
        ("low", 6, extremal_lengths(m, 6, m), LOW),
        ("high", 4, extremal_lengths(m, 4, E // G + 1), HIGH),
    ):
        assert lengths == ((68, 1, 1, 1, 1, 1) if mode == "low" else (42, 29, 1, 1))
        rank = optimal_rank_profile(r, m, p, 6)
        assert all(
            rank[i][j] == explicit_rank(i, j, mode)
            for i in range(1, r + 1)
            for j in range(1, m + 1)
        )
        w = graded_bound(rank, lengths, r, m)

        @cache
        def total(i, j):
            if i == 2:
                return pencil_total(j, lengths, m)
            if j == 2:
                return 2 + max(0, i - 6)
            defect = rank[i][j] - rank[i - 1][j] - 1
            return total(i - 1, j) + total(i, j - 1) - defect

        for i in range(2, r + 1):
            for j in range(2, m + 1):
                assert total(i, j) == sum(w(a, i, j) for a in range(j))
                if i >= 4 and j >= 5:
                    assert total(i, j) == path_cap(i, j, lengths, m, mode)
                for a in range(1, j):
                    assert w(a, i, j) >= 0
                    if j < m:
                        assert 2 * w(a, i, j) <= w(a, i, j - 1) + w(a, i, j + 1)
        assert total(r, m) == expected < B
        outputs[mode] = expected
        print(mode, "cap", expected, "margin", B - expected)
    assert max(small_u, small_v, *outputs.values()) == small_v
    assert choose(135, r) < (r + 1 - 43) * (small_v + 1)
    # The pointwise maximum of the pencil branches is strictly weaker.
    rank = optimal_rank_profile(r, m, 4, 6)

    @cache
    def mixed(a, i, j):
        if a == 0:
            return j
        if a >= j or i == 1:
            return 0
        if a == 1:
            return i * j - rank[i][j]
        value = mixed(a, i - 1, j) + mixed(a - 1, i, j - 1)
        if i == 2:
            low = max(0, j - a - 5)
            high = max(0, chain_dimension((42, 29, 1, 1), a) - (m - j))
            value = min(value, max(low, high))
        return value

    mixed_total = sum(mixed(a, r, m) for a in range(m))
    assert mixed_total == 145726159256068920638002354530299589975 > HIGH
    print("pointwise branch mixing cap", mixed_total)


def frontier_checks():
    # These are sufficient rank hypotheses, not asserted production inputs.
    rows = []
    for r, m, p, q, expected in (
        (72, 62, 5, 5, 164361978691936116576901131934167976950),
        (72, 62, 5, 6, 136669840179188247373695935848401122250),
        (72, 62, 6, 5, 139710158905128296029995804561717499275),
        (66, 68, 8, 8, 163218875600624220358837457797017150900),
        (66, 68, 9, 9, 153357834934928793418763043259638185244),
    ):
        rank = optimal_rank_profile(r, m, p, q)
        lengths = extremal_lengths(m, p, m)
        w = graded_bound(rank, lengths, r, m)
        result = sum(w(a, r, m) for a in range(m))
        assert result == expected
        rows.append((r, m, p, q, result, result <= B))
    assert not rows[0][-1] and all(row[-1] for row in rows[1:3])
    assert not rows[3][-1] and rows[4][-1]
    print("additional rank hypotheses (not proved for all lists)", rows)


def rref(rows, p, columns):
    a = [[c % p for c in row] for row in rows]
    pivots = []
    for col in range(columns):
        pivot = next((k for k in range(len(pivots), len(a)) if a[k][col]), None)
        if pivot is None:
            continue
        h = len(pivots)
        a[h], a[pivot] = a[pivot], a[h]
        z = pow(a[h][col], -1, p)
        a[h] = [c * z % p for c in a[h]]
        for k in range(len(a)):
            if k != h and a[k][col]:
                z = a[k][col]
                a[k] = [(c - z * d) % p for c, d in zip(a[k], a[h])]
        pivots.append(col)
    return a, pivots


def kernel(rows, columns, p):
    a, pivots = rref(rows, p, columns)
    result = []
    for col in range(columns):
        if col in pivots:
            continue
        v = [0] * columns
        v[col] = 1
        for k, pivot in enumerate(pivots):
            v[pivot] = -a[k][col] % p
        result.append(v)
    return result


def polynomial_product(f, g, p):
    out = [0] * (len(f) + len(g) - 1)
    for i, x in enumerate(f):
        for j, y in enumerate(g):
            out[i + j] = (out[i + j] + x * y) % p
    return out


def tensor_dimension(a, u, v, p):
    """Actual symmetric tensors; no factorial normalization or division.

    Matrix convention follows the supplied degree-resolved diagonal probe.
    """
    if a == 0:
        return len(v)
    source = list(combinations_with_replacement(range(len(u)), a))
    target = list(combinations_with_replacement(range(len(u)), a - 1))
    index = {tail: k for k, tail in enumerate(target)}
    degree_size = len(u[0]) + len(v[0]) - 1
    columns = len(source) * len(v)
    rows = [[0] * columns for _ in range(len(target) * degree_size)]
    products = [[polynomial_product(f, g, p) for g in v] for f in u]
    for k, indices in enumerate(source):
        for t in set(indices):
            tail = list(indices)
            tail.remove(t)
            start = index[tuple(tail)] * degree_size
            for ell in range(len(v)):
                for d, c in enumerate(products[t][ell]):
                    rows[start + d][k * len(v) + ell] = c
    return columns - len(rref(rows, p, columns)[1])


def monomials(degrees):
    size = max(degrees) + 1
    return [[int(k == d) for k in range(size)] for d in degrees]


def exact_polynomial_checks():
    checks = 0
    # Bounded chains attain the partition cap as actual polynomial spaces.
    # Distinct residues mod h make all four chains independent.
    lengths = (5, 3, 1, 1)
    h = 5
    degrees = [residue + h * k for residue, length in enumerate(lengths) for k in range(length)]
    for p in (2, 3, 101, 1009, BLS):
        u = monomials((0, h))
        v = monomials(degrees)
        for a in range(6):
            assert tensor_dimension(a, u, v, p) == chain_dimension(lengths, a)
            checks += 1
        # A nontrivial Möbius basis change preserves the same pencil.
        u = [[(f + g) % p for f, g in zip(u[0], u[1])], u[1]]
        for a in range(1, 5):
            assert tensor_dimension(a, u, v, p) == chain_dimension(lengths, a)
            checks += 1
    # Concrete evaluation cuts. Finite checks do not establish genericity.
    for p in (101, 1009, BLS):
        u = monomials((0, h))
        parent = monomials(degrees)
        for cuts in (1, 2, 3):
            points = tuple(range(1, cuts + 1))
            ker = kernel([[pow(x, d, p) for d in degrees] for x in points], len(parent), p)
            v = [
                [sum(c * f[d] for c, f in zip(row, parent)) % p for d in range(len(parent[0]))]
                for row in ker
            ]
            assert len(v) == len(parent) - cuts
            for a in range(1, 6):
                assert tensor_dimension(a, u, v, p) == max(0, chain_dimension(lengths, a) - cuts)
                checks += 1
    print("exact polynomial diagonal nullities", checks)


def main():
    if not __debug__:
        raise SystemExit("Assertions must be enabled")
    chain_optimization_checks()
    sector_checks()
    frontier_checks()
    exact_polynomial_checks()
    print("PASS: all exact certificates and regressions")


if __name__ == "__main__":
    main()
