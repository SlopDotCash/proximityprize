#!/usr/bin/env python3
"""Exact cubic-quartet puncture code and degree-13 projection exclusion.

Standard library only. No floating point, network, or unverified primality claim.
The written all-field proof is in docs/research/proximity-gap/pp26-puncture.md.
"""

import argparse
from collections import Counter
from itertools import combinations, product
from random import Random

if not __debug__:
    raise RuntimeError("Run without -O: assertions are part of the certificate.")

P2 = 2**30 * (2**129 + 13) + 1
LIFT_PRIME = 553 * 2**768 + 1
PAIRS = tuple(combinations(range(4), 2))
EDGE_SITES = ((0, 2, 4), (5, 13), (14,), (6,), (7, 15), (8, 10, 12))
EDGE_AT = {j: edge for edge, sites in zip(PAIRS, EDGE_SITES) for j in sites}


# Integral arithmetic in Z[z]/(z^8+1), used only for symbolic certificates.
class Cyclo(tuple):
    def __new__(cls, a=0):
        return super().__new__(cls, (a,) + (0,) * 7 if isinstance(a, int) else a)

    def __add__(self, other):
        other = Cyclo(other)
        return Cyclo(a + b for a, b in zip(self, other))

    __radd__ = __add__

    def __neg__(self):
        return Cyclo(-a for a in self)

    def __sub__(self, other):
        return self + -Cyclo(other)

    def __rsub__(self, other):
        return Cyclo(other) + -self

    def __mul__(self, other):
        other = Cyclo(other)
        out = [0] * 8
        for i, a in enumerate(self):
            for j, b in enumerate(other):
                out[(i + j) % 8] += a * b * (1 if i + j < 8 else -1)
        return Cyclo(out)

    __rmul__ = __mul__


def zpower(j):
    return Cyclo((1 if j % 16 < 8 else -1) if i == j % 8 else 0 for i in range(8))


def padd(a, b):
    zero = a[0] * 0
    return [
        (a[i] if i < len(a) else zero) + (b[i] if i < len(b) else zero)
        for i in range(max(len(a), len(b)))
    ]


def pscale(a, c):
    return [v * c for v in a]


def pmul(a, b):
    out = [a[0] * 0] * (len(a) + len(b) - 1)
    for i, x in enumerate(a):
        for j, y in enumerate(b):
            out[i + j] = out[i + j] + x * y
    return out


def peval(a, x):
    out = a[0] * 0
    for v in reversed(a):
        out = out * x + v
    return out


def seed(w, power):
    one = w * 0 + 1
    beta, alpha = power(w, 2), power(w, 14)
    r, v = [-alpha, one], [alpha, one]
    c, d = [beta, one * 0, one], [-alpha, one * 0, one]
    rc, sc, rd, sd = pmul(r, c), pmul(v, c), pmul(r, d), pmul(v, d)
    a = padd(rc, pscale(sd, -beta))
    m = padd(pscale(rd, beta), pscale(sc, -one))
    rows = [[[one * 0], a, rc, rc], [[one * 0], [one * 0], sc, pscale(rd, beta)]]
    f = [pmul(rc, m), pscale(pmul(pmul(a, r), d), -beta), pmul(pmul(a, v), c)]
    f = [pscale(padd(padd(f[0], f[1]), f[2]), -one)] + f
    return rows, f, (a, c, r, v, d, m)


def symbolic():
    rows, f, factors = seed(zpower(1), lambda w, j: zpower(j))
    zero = Cyclo(0)
    assert f[0] == pscale(pmul(pmul(factors[3], factors[4]), factors[5]), -zpower(2))
    for row in rows:
        assert all(
            v == zero
            for v in padd(padd(pmul(f[1], row[1]), pmul(f[2], row[2])), pmul(f[3], row[3]))
        )
    for j in range(16):
        x = zpower(j)
        values = [[peval(row[h], x) for row in rows] for h in range(4)]
        equal = [edge for edge in PAIRS if values[edge[0]] == values[edge[1]]]
        assert equal == ([EDGE_AT[j]] if j in EDGE_AT else [])
        if equal:
            i, k = equal[0]
            fv = [peval(v, x) for v in f]
            assert fv[i] != zero and fv[i] == -fv[k]
            assert all(fv[h] == zero for h in range(4) if h not in (i, k))
    for edge, fac, sites in zip(PAIRS, factors, EDGE_SITES):
        assert [j for j in range(16) if peval(fac, zpower(j)) == zero] == list(sites)
    # The six locators are pairwise disjoint, with total degree twelve.
    assert sum(len(fac) - 1 for fac in factors) == 12
    assert [len(v) - 1 for v in f] == [6] * 4
    # General embedding bounds: |R|,|S|,|C|,|D| <= 2, so every
    # coordinate of a nonzero seed difference has absolute value <= 8.
    # A projection incidence row has four entries, hence norm <= 16.
    # Each 4-minor over Q(zeta_64) has norm <= (16^4)^32 = 2^512.
    assert (16**4) ** 32 == 2**512 < LIFT_PRIME
    print("symbolic: six edge factors, four signed faces, two syzygies; norm ceiling 2^512")


def root(p, n):
    g = next(g for g in range(2, 256) if pow(g, (p - 1) // 2, p) == p - 1)
    x = pow(g, (p - 1) // n, p)
    assert (p - 1) % n == 0 and pow(x, n // 2, p) == p - 1 and pow(x, n, p) == 1
    return x


def modpoly(a, p):
    return [x % p for x in a]


def value(a, x, p):
    out = 0
    for c in reversed(a):
        out = (out * x + c) % p
    return out


def locator(xs, p):
    out = [1]
    for x in xs:
        out = modpoly(pmul(out, [-x, 1]), p)
    return out


def rref(rows, p, ncols=None):
    a = [[x % p for x in row] for row in rows]
    ncols = len(a[0]) if ncols is None else ncols
    pivots = []
    for j in range(ncols):
        r = len(pivots)
        k = next((k for k in range(r, len(a)) if a[k][j]), None)
        if k is None:
            continue
        a[r], a[k] = a[k], a[r]
        scale = pow(a[r][j], -1, p)
        a[r] = [x * scale % p for x in a[r]]
        for i in range(len(a)):
            if i != r and a[i][j]:
                c = a[i][j]
                a[i] = [(x - c * y) % p for x, y in zip(a[i], a[r])]
        pivots.append(j)
    return a, pivots


def inverse_pairing(f, p):
    # Right inverse for sum f_i W_i, with deg W_i <= 3.
    matrix = [
        [
            f[i + 1][j - e] % p if 0 <= j - e < len(f[i + 1]) else 0
            for i in range(3)
            for e in range(4)
        ]
        + [int(j == k) for k in range(10)]
        for j in range(10)
    ]
    a, pivots = rref(matrix, p, 12)
    assert len(pivots) == 10
    inverse = [[0] * 10 for _ in range(12)]
    for i, col in enumerate(pivots):
        inverse[col] = a[i][12:]
    for j in range(10):
        assert [sum(matrix[r][c] * inverse[c][j] for c in range(12)) % p for r in range(10)] == [
            int(r == j) for r in range(10)
        ]
    return inverse


def complete(q, inverse, s, p):
    """Explicit degree < 4s translated row with face pairing q."""
    out = [[0] * (4 * s) for _ in range(4)]
    for r in range(s):
        qr = [q[r + s * j] if r + s * j < len(q) else 0 for j in range(10)]
        for h in range(3):
            for e in range(4):
                out[h + 1][r + s * e] = sum(a * b for a, b in zip(inverse[4 * h + e], qr)) % p
    return out


def incidence_rows(xs, k):
    rows = []
    for j, x in enumerate(xs):
        if j % 16 not in EDGE_AT:
            continue
        edge = EDGE_AT[j % 16]
        row = [0] * (3 * k)
        for h, sign in zip(edge, (1, -1)):
            if h:
                for e in range(k):
                    row[(h - 1) * k + e] = sign * x**e
        rows.append(row)
    return rows


def puncture_checks(p, s):
    n = 16 * s
    z = root(p, n)
    xs = [pow(z, j, p) for j in range(n)]
    w = pow(z, s, p)
    _, f, _ = seed(w, lambda w, j: pow(w, j, p))
    f = [modpoly(a, p) for a in f]
    inverse = inverse_pairing(f, p)
    marked = [j for j in range(n) if j % 16 in EDGE_AT]
    rng = Random(26 + s)
    supports = []
    for ell in (2 * s, 2 * s + 1, 2 * s + 2, 3 * s + 1, 4 * s + 2):
        supports += [set(marked[:ell]), set(rng.sample(marked, ell))]
    for support in supports:
        ell = len(support)
        if ell <= 2 * s:
            continue
        outside = locator([xs[j] for j in marked if j not in support], p)
        h = ell - 2 * s - 1
        residuals = ([1], [0, 1] if h else [3])
        completed = [complete(modpoly(pmul(outside, q), p), inverse, s, p) for q in residuals]
        directions = set()
        for j in marked:
            i, k = EDGE_AT[j % 16]
            delta = tuple(
                (value(row[i], xs[j], p) - value(row[k], xs[j], p)) % p for row in completed
            )
            if j not in support:
                assert delta == (0, 0)
            else:
                assert delta != (0, 0)
                fi = value(f[i], pow(xs[j], s, p), p)
                assert fi != 0
                common = value(outside, xs[j], p) * pow(fi, -1, p) % p
                assert delta == tuple(common * value(q, xs[j], p) % p for q in residuals)
                directions.add(delta[1] * pow(delta[0], -1, p) % p)
        assert len(directions) == (ell if h else 1)
    # Exact rank on arbitrary, deliberately nonuniform deleted sets.
    matrix = incidence_rows(xs, 4 * s)
    for support in supports:
        kept = [row for j, row in zip(marked, matrix) if j not in support]
        _, pivots = rref(kept, p, 12 * s)
        assert 12 * s - len(pivots) == 2 * s + max(0, len(support) - 2 * s)
    print(
        "puncture:",
        p,
        "s=",
        s,
        "nonuniform supports=",
        len(supports),
        "completion and dimensions passed",
    )


def variable_degree_checks(p):
    s = 4
    z = root(p, 16 * s)
    xs = [pow(z, j, p) for j in range(16 * s)]
    _, base, _ = seed(pow(z, s, p), lambda w, j: pow(w, j, p))
    f = [[base[h][j // s] % p if j % s == 0 else 0 for j in range(6 * s + 1)] for h in range(4)]
    marked = [j for j in range(16 * s) if j % 16 in EDGE_AT]
    for d in (11, 13, 15, 23):
        dimension = d + 6 * s + 1
        columns = 3 * (d + 1)
        a = [
            [
                f[i + 1][j - e] if 0 <= j - e < len(f[i + 1]) else 0
                for i in range(3)
                for e in range(d + 1)
            ]
            + [int(j == k) for k in range(dimension)]
            for j in range(dimension)
        ]
        reduced, pivots = rref(a, p, columns)
        assert len(pivots) == dimension
        inverse = [[0] * dimension for _ in range(columns)]
        for i, col in enumerate(pivots):
            inverse[col] = reduced[i][columns:]
        for ell in (6 * s - d, 6 * s - d + 1):
            support = set(marked[:ell])
            q = locator([xs[j] for j in marked if j not in support], p)
            for residual in ([1], [0, 1] if ell > 6 * s - d else [3]):
                target = modpoly(pmul(q, residual), p)
                target += [0] * (dimension - len(target))
                coeff = [sum(a * b for a, b in zip(row, target)) % p for row in inverse]
                heads = [[0]] + [coeff[i * (d + 1) : (i + 1) * (d + 1)] for i in range(3)]
                assert [
                    sum(a[j][c] * coeff[c] for c in range(columns)) % p for j in range(dimension)
                ] == target
                for j in marked:
                    i, k = EDGE_AT[j % 16]
                    delta = (value(heads[i], xs[j], p) - value(heads[k], xs[j], p)) % p
                    assert (delta != 0) == (j in support)
        print(
            "degree:",
            d,
            "length=64 pairing rank=",
            dimension,
            "translated kernel=",
            columns - dimension,
        )


def all_base_punctures(p):
    xs = [pow(root(p, 16), j, p) for j in range(16)]
    rows = incidence_rows(xs, 4)
    for mask in range(1 << 12):
        kept = [row for i, row in enumerate(rows) if mask >> i & 1]
        _, pivots = rref(kept, p, 12)
        assert len(pivots) == min(mask.bit_count(), 10)
    print("base punctures:", p, "all 4096 subsets have rank min(size,10)")


def interpolate(xs, ys, p):
    x1, x2, x3 = xs
    y1, y2, y3 = ys
    left = (y3 - y2) * (x3 - x1) % p
    right = (y3 - y1) * (x3 - x2) % p
    coeff = (
        (left * y1 - right * y2) % p,
        (right * y2 * x1 - left * y1 * x2) % p,
        (left - right) % p,
        (right * x1 - left * x2) % p,
    )
    scale = pow(next(c for c in coeff if c), -1, p)
    coeff = tuple(c * scale % p for c in coeff)
    a, b, c, d = coeff
    assert (a * d - b * c) % p != 0
    assert all((a * x + b - y * (c * x + d)) % p == 0 for x, y in zip(xs, ys))
    return coeff


def projection_search(p, root_power=1):
    assert root_power % 2 == 1 and 1 <= root_power < 64
    z = pow(root(p, 64), root_power, p)
    w = pow(z, 4, p)
    rows, _, _ = seed(w, lambda w, j: pow(w, j, p))
    planes = [
        tuple(tuple(value(row[h], pow(w, j, p), p) for row in rows) for h in range(4))
        for j in range(16)
    ]
    differences = [
        [((b[0] - a[0]) % p, (b[1] - a[1]) % p) for a, b in combinations(row, 2) if a != b]
        for row in planes
    ]
    shear = next(
        t for t in range(97) if all((dy + t * dx) % p for row in differences for dx, dy in row)
    )
    slopes = [
        set(-dx * pow((dy + shear * dx) % p, -1, p) % p for dx, dy in row) for row in differences
    ] * 4
    xs = [pow(z, j, p) for j in range(64)]
    holes = [j for j in range(64) if j % 16 not in EDGE_AT]
    maps = set()
    triples = 0
    for i, j, k in combinations(holes, 3):
        for ys in product(slopes[i], slopes[j], slopes[k]):
            if len(set(ys)) == 3:
                triples += 1
                maps.add(interpolate((xs[i], xs[j], xs[k]), ys, p))
    hist = Counter()
    for a, b, c, d in maps:

        def hit(i):
            den = (c * xs[i] + d) % p
            num = (a * xs[i] + b) % p
            return den != 0 and any((den * y - num) % p == 0 for y in slopes[i])

        private = sum(hit(i) for i in holes)
        if private >= 4:
            alternate = private + sum(hit(i) for i in range(64) if i not in holes)
            hist[private, alternate] += 1
    expected = {(4, 4): 64} if p == 65537 else {}
    assert dict(hist) == expected
    assert len(maps) == (84928 if p == 65537 else 85120)
    print(
        "projection:",
        p,
        "root power=",
        root_power,
        "triples=",
        triples,
        "maps=",
        len(maps),
        "(hole hits, all new hits)=",
        dict(hist),
    )


def main():
    parser = argparse.ArgumentParser(description=__doc__, allow_abbrev=False)
    parser.add_argument(
        "--all-second-roots", action="store_true", help="Check all 32 primitive roots at P2"
    )
    parser.add_argument(
        "--skip-projection", action="store_true", help="Only the algebra and puncture regressions"
    )
    args = parser.parse_args()
    symbolic()
    # Proth's criterion: p=k*2^m+1, k odd <2^m, and 3^((p-1)/2)=-1.
    assert 553 % 2 == 1 and 553 < 2**768
    assert pow(3, (LIFT_PRIME - 1) // 2, LIFT_PRIME) == LIFT_PRIME - 1
    assert P2 // 2**128 == 2**31
    for p in (17, 97, 65537, P2):
        all_base_punctures(p)
        for s in (1, 2, 4):
            if (p - 1) % (16 * s) == 0:
                puncture_checks(p, s)
    variable_degree_checks(P2)
    if not args.skip_projection:
        for p in (65537, P2, LIFT_PRIME):
            projection_search(p)
        if args.all_second_roots:
            for exponent in range(3, 64, 2):
                projection_search(P2, exponent)
    print("PASS: exact arithmetic throughout; no production threshold improvement asserted")


if __name__ == "__main__":
    main()
