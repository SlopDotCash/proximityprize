"""Exact higher-product bounds and nodal controls for the BLS balanced case.

Standard library only. Generic statements have written proofs in
pp26-castelnuovo.md. A nonzero specialized minor proves a generic lower
rank, while the node equations prove the matching upper rank. No sample
is used as a universal upper bound. Run with assertions enabled.
"""

if __name__ == "__main__":
    import argparse

    argparse.ArgumentParser(description=__doc__, allow_abbrev=False).parse_args()

from fractions import Fraction
from itertools import combinations, combinations_with_replacement
from math import comb, prod

N = 2**30
D = N // 2 - 1
A = 549453955
E = N - A
G = A - D
BLS = 52435875175126190479447740508185965837690552500527637822603658699938581184513
B = BLS // 2**128
PAIRS = ((0, 1), (2, 3), (4, 6))


def choose(n, k):
    return comb(n, k) if 0 <= k <= n else 0


def castelnuovo(m, d, q):
    """Written hyperplane lower bound, not a numerical substitute for proof."""
    assert m >= 3 and d >= m - 1 and q >= 0
    return 1 + sum(min(d, j * (m - 2) + 1) for j in range(1, q + 1))


def plane_hilbert(d, q):
    return choose(q + 2, 2) - choose(q - d + 2, 2)


def rref(rows, p=None):
    if not rows:
        return [], []
    a = [[x % p if p else Fraction(x) for x in row] for row in rows]
    pivots = []
    for j in range(len(a[0])):
        k = next((k for k in range(len(pivots), len(a)) if a[k][j]), None)
        if k is None:
            continue
        i = len(pivots)
        a[i], a[k] = a[k], a[i]
        z = pow(a[i][j], -1, p) if p else 1 / a[i][j]
        a[i] = [x * z % p if p else x * z for x in a[i]]
        for k in range(len(a)):
            if k != i and a[k][j]:
                z = a[k][j]
                a[k] = [(x - z * y) % p if p else x - z * y for x, y in zip(a[k], a[i])]
        pivots.append(j)
        if len(pivots) == len(a):
            break
    return a, pivots


def basis(rows, p=None):
    a, pivots = rref(rows, p)
    return a[: len(pivots)]


def kernel(rows, p=None):
    a, pivots = rref(rows, p)
    out = []
    for j in range(len(rows[0])):
        if j in pivots:
            continue
        v = [0] * len(rows[0])
        v[j] = 1
        for i, k in enumerate(pivots):
            v[k] = -a[i][j] % p if p else -a[i][j]
        out.append(v)
    return out


def mul(a, b, p=None):
    out = [0] * (len(a) + len(b) - 1)
    for i, x in enumerate(a):
        for j, y in enumerate(b):
            out[i + j] += x * y
    return [x % p for x in out] if p else out


def product_basis(u, v, p=None):
    return basis([mul(a, b, p) for a in u for b in v], p)


def nodal(degree, pairs, cuts=(), p=None):
    """Residual series after dividing out the common cut polynomial."""

    def factor(x):
        return prod(x - z for z in cuts)

    return kernel(
        [[factor(a) * a**j - factor(b) * b**j for j in range(degree + 1)] for a, b in pairs], p
    )


def power_rank(space, q, p=None):
    rows = []
    for indices in combinations_with_replacement(range(len(space)), q):
        f = [1]
        for i in indices:
            f = mul(f, space[i], p)
        rows.append(f)
    return len(basis(rows, p))


def arithmetic():
    assert B == 154095187621958656428822154526901524485
    assert (E, G, A // G) == (524287869, 12583044, 43)
    expected = [
        (63, 77),
        (64, 75),
        (64, 74),
        (65, 73),
        (66, 72),
        (67, 70),
        (68, 69),
        (70, 68),
        (71, 67),
        (72, 66),
        (73, 66),
        (75, 65),
    ]
    rows = []
    for r, expected_pair in zip(range(61, 73), expected):
        s, m = 133 - r, 134 - r
        assert D // (r - 1) < G and E // (m - 1) < G
        du = next(d for d in range(r - 1, r + 12) if choose(s + d + 3, s) // (s + 1) > B)
        dv = next(d for d in range(m - 1, m + 12) if choose(r + d + 1, r) // (r + 1) > B)
        assert (du, dv) == expected_pair
        assert du <= 2 * r - 3 and dv <= 2 * m - 3
        for q in range(1, 65):
            assert castelnuovo(r, du, q) == r + (q - 1) * du
            assert castelnuovo(m, dv, q) == m + (q - 1) * dv
        # Recheck the two-dimensional fibre repair's numerical budget.
        assert E // ((m - 1) // 2) < 2 * G
        assert choose(135, r) < B * (r + 1 - A // G)
        rows.append((r, s, du, dv, r + du, m + dv))
    assert rows[5] == (66, 67, 67, 70, 133, 138)
    print("BLS rank floors (r,s,dU,dV,U-square,V-square):", rows)
    print("balanced powers: dim U^q >= 67q-1; dim V^q >= 70q-2")
    # The bound cannot be increased from dimensions and degree alone.
    checks = 0
    for m in range(5, 13):
        for c in range(0, min(4, m - 1)):
            d = m + c - 1
            support = {0, *range(c + 1, d + 1)}
            assert len(support) == m and d >= 2 * c + 1
            powers = {0}
            for q in range(1, 7):
                powers = {a + b for a in powers for b in support}
                assert len(powers) == castelnuovo(m, d, q) == q * d - c + 1
                checks += 1
    print("exact monomial sharpness checks:", checks)


def nodal_products():
    checks = 0
    # Direct coefficient multiplication, independent of the closed formula.
    for p in (1009, 65537, BLS):
        for pairs, d in ((PAIRS[:2], 11), (PAIRS, 14)):
            space = nodal(d, pairs, p=p)
            current = [[1]]
            for q in range(1, 6):
                current = product_basis(current, space, p)
                assert len(current) == q * d + 1 - len(pairs)
                checks += 1
        u, v = nodal(11, PAIRS[:2], p=p), nodal(14, PAIRS, p=p)
        assert len(product_basis(u, v, p)) == 11 + 14 - 1
        checks += 1
    # Production dimensions: direct square and rational-pencil ranks.
    for p in (1009, BLS):
        u, v = nodal(67, PAIRS[:2], p=p), nodal(70, PAIRS, p=p)
        assert (len(u), len(v)) == (66, 68)
        assert len(product_basis(u, u, p)) == 133
        assert len(product_basis(v, v, p)) == 138
        assert len(product_basis(u, v, p)) == 136
        a, b = [-3, 0, 2], [-3, 2, 0]
        pencil = [mul(a, f, p) for f in v] + [mul(b, f, p) for f in v]
        assert len(basis(pencil, p)) == 71  # growth exactly three
        checks += 4
    print("direct nodal product and pencil rank checks:", checks)


def shortened_products():
    # These are actual cuts of parents of dimensions 66 and 68, including over Q.
    u_cuts, v_cuts = tuple(range(10, 73)), tuple(range(100, 165))
    assert (len(u_cuts), len(v_cuts)) == (63, 65)
    assert set(u_cuts).isdisjoint(v_cuts)
    checks = 0
    for p in (None, 1009, 65537, BLS):
        u = nodal(4, PAIRS[:2], u_cuts, p)
        v = nodal(5, PAIRS, v_cuts, p)
        v4 = nodal(6, PAIRS, v_cuts[:-1], p)
        assert (len(u), len(v), len(v4)) == (3, 3, 4)
        assert len(product_basis(u, v, p)) == 8
        assert len(product_basis(u, v4, p)) == 9
        checks += 2
        for q in range(1, 7):
            assert power_rank(u, q, p) == plane_hilbert(4, q)
            assert power_rank(v, q, p) == plane_hilbert(5, q)
            checks += 2
    print("exact shortened ranks over Q, 1009, 65537, BLS:", checks)
    print("R(3,3)=8 and R(3,4)=9; self-power ranks are quartic/quintic plane ranks")


def pencil_and_fibre_controls():
    # Determinant of the node-pair equations for a quadratic rational map.
    mat = [[1, a + b, a * b] for a, b in PAIRS]
    det = sum(
        mat[0][j]
        * (mat[1][(j + 1) % 3] * mat[2][(j + 2) % 3] - mat[1][(j + 2) % 3] * mat[2][(j + 1) % 3])
        for j in range(3)
    )
    assert det == 42
    assert 70 < 3 * ((68 - 1) // 2)
    for m in range(12, 201):
        assert m + 2 < 3 * ((m - 1) // 2)
    # Characteristic seven is an indispensable negative control.
    assert len(basis(mat, 7)) == 2
    for p in (1009, 65537, BLS):
        assert len(basis(mat, p)) == 3
    # Five lines, ten intersection points: each zero set has size four.
    edges = list(combinations(range(5), 2))
    points = [(-(i + j), -i * j) for i, j in edges]
    zero_sets = [{k for k, (x, y) in enumerate(points) if y - i * x - i * i == 0} for i in range(5)]
    assert len(set(points)) == 10 and all(len(z) == 4 for z in zero_sets)
    assert 10 < 3 * 4
    assert len(basis([[1, x, y] for x, y in points])) == 3
    assert all(
        not all(set(selected) & z for z in zero_sets) for selected in combinations(range(10), 2)
    )
    assert any(all(set(selected) & z for z in zero_sets) for selected in combinations(range(10), 3))
    print("pencil determinant 42; rank-three fibre requires three coordinate factors")


def main():
    if not __debug__:
        raise SystemExit("Run with assertions enabled")
    arithmetic()
    nodal_products()
    shortened_products()
    pencil_and_fibre_controls()
    print("PASS: higher-product bounds and all exact positive/negative controls")


if __name__ == "__main__":
    main()
