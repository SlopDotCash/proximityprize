"""Independent modular checks. Checks for half-successor-critical-points.md. Standard library."""

import argparse
from fractions import Fraction as F
from itertools import combinations
from math import comb
from random import Random

if __name__ == "__main__":
    argparse.ArgumentParser(description=__doc__, allow_abbrev=False).parse_args()
if not __debug__:
    raise RuntimeError("This verifier requires Python assertions")

N = 1 << 30
P1 = (1 << 158) + 192 * N + 1
D = N // 4 - 1


def trim(a):
    a = [u % p for u in a]
    while a and not a[-1]:
        a.pop()
    return a


def add(*fs):
    a = [0] * max(map(len, fs))
    for f in fs:
        for i, v in enumerate(f):
            a[i] += v
    return trim(a)


def mul(f, *gs):
    for g in gs:
        a = [0] * (len(f) + len(g))
        for i, v in enumerate(f):
            for j, w in enumerate(g):
                a[i + j] += v * w
        f = trim(a)
    return f


def sub(f, g):
    return add(f, [-x for x in g])


def der(f):
    return trim(i * x for i, x in enumerate(f) if i)


def rem(f, g):
    f = f[:]
    while f and len(f) >= len(g):
        q = f[-1] * pow(g[-1], -1, p) % p
        f = sub(f, [0] * (len(f) - len(g)) + [q * u for u in g])
    return f


def gcd(f, g):
    while g:
        f, g = g, rem(f, g)
    return f


def ev(f, x):
    return sum(v * x**i for i, v in enumerate(f)) % p


def wr(f, g):
    return sub(mul(der(f), g), mul(f, der(g)))


def loc(s):
    return mul([1], *([(-t) % p, 1] for t in s))


def rank(rows):
    piv = {}
    for row in rows:
        row = trim(row)
        while row and len(row) in piv:
            row = sub(row, mul([row[-1]], piv[len(row)]))
        if row:
            piv[len(row)] = mul([pow(row[-1], -1, p)], row)
    return len(piv)


def basis():
    # affine coordinates listed in ascending order
    X = [0, 1]
    P = loc([0, 1])
    L = [[1, -2], [0, 1, 1], [0, 2, 0, 1]]
    ans = []
    for d in map(trim, L):
        a = trim([d[0], d[1] - d[0], -sum(d) - d[1]])
        g = add(mul(X, a), mul(P, d))
        assert len(a) <= 3 and not rem(g, mul(X, X, X))
        assert not rem(sub(g, a), loc([1] * 3))
        ans.append((d, g, a))
    # Fixed jet determinant and the moving two-row minors.
    lin = []
    for (d, g, a), (f, b, c) in combinations(ans, 2):
        det = sub(mul(g, c), mul(a, b))
        assert not rem(det, mul(P, P, P)) and len(det) <= 8
        lin.append(det[-2:] if len(det) == 8 else [det[-1], 0])
        assert len(wr(d, f)) <= 5
        q = sub(mul(d, c), mul(a, f))
        assert not rem(q, mul(P, P)) and len(q) <= 6
    assert rank(lin) == 2
    return ans


def matrix(I, J, R, S, moving, label):
    d = 3
    n = 16
    U = loc([]) + [0] * (n - 1) + [-1]  # 1-x^n
    X = [0, 1]
    W = wr(I, J)
    # Clear T''/T' and 2u'/(u-1) - (n-1)/x directly.
    s_num = sub(mul([2], X, der(U)), mul([n - 1], U))
    E = add(mul(X, U, sub(mul(der(W), J), mul([2], W, der(J)))), mul(s_num, W, J))
    B0 = sub(mul(I, E), mul([2], X, U, W, W))
    B1 = mul(J, E)
    b = max(len(B0), len(B1)) - len(gcd(B0, B1))
    c = len(W) - len(gcd(W, der(W)))
    c -= sum(ev(W, x) == 0 for x in [0] + H)
    assert b == n + d + c
    Fprod = mul(I, J, sub(I, J))
    assert len(Fprod) == 10 and not rem(U, Fprod)
    for x in moving:
        assert ev(Fprod, x) * ev(S, x) % p and ev(sub(mul(I, S), mul(J, R)), x) == 0
        assert ev(der(sub(mul(I, S), mul(J, R))), x)
    pairs = basis()

    def subst(f, k, Y, Z):
        return add(*(mul([a], *([Y] * j + [Z] * (k - j))) for j, a in enumerate(f)))

    def contactrow(t):
        l = [ev(a, t) for a in (I, J, R, S, W, wr(R, S))]
        _i, j, r, s, w, rw = l
        y = r * pow(s, -1, p) % p
        lam = (w * s * s) * pow((w * s * s - rw * j * j) % p, -1, p) % p
        return (
            [ev(f, y) for f, g, a in pairs],
            [(y * (y - 1) * ev(der(f), y) + lam * ev(a, y)) % p for f, g, a in pairs],
            lam,
        )

    Eqs = [subst(f, 3, R, S) for f, g, a in pairs]
    Z = [
        sub(mul(B1, subst(g, 5, I, J)), mul(B0, subst(a, 5, I, J))) for f, g, a in pairs
    ]
    # Each zero of W should occur with at least equal multiplicity in B's Wronskian.
    assert not rem(wr(B0, B1), W)
    assert not rem(sub(mul(B0, J), mul(B1, I)), U)
    for x in H:
        if ev(W, x):
            assert not rem(sub(mul(B0, [ev(J, x)]), mul(B1, [ev(I, x)])), loc([x] * 3))
    slopes = []
    for ix, t in enumerate(moving):
        row, row2, lam = contactrow(t)
        slopes.append(lam)
        vec = [
            (row[i - 2] * row2[i - 1] - row[i - 1] * row2[i - 2]) % p for i in range(3)
        ]
        assert any(vec)
        # Choose a polynomial curve of coefficients obeying the moving identity,
        # specializing to vec at t.
        q = next(i for i in range(3) if ev(Eqs[i], t))
        z = sub(
            mul(Eqs[q], add(*(mul([v], f) for v, f in zip(vec, Z)))),
            mul(Z[q], add(*(mul([v], f) for v, f in zip(vec, Eqs)))),
        )
        assert not rem(z, mul(Fprod, Fprod, Fprod, loc(moving), loc([t])))
    h = (d - 1) // 2
    rows = []
    both = []
    for eq, v in zip(Eqs, Z):
        for j in range(h + 1):
            rows.append([0] * j + eq)
            both.append([0] * j + eq + [0] * (h + 8 - j - len(eq)) + [0] * j + v)
    assert rank(both) == len(both)
    print(
        label,
        "B degree",
        b,
        "off-grid critical",
        c,
        "slopes",
        slopes,
        "moving kernel dimension",
        len(rows) - rank(rows),
        "joint rank",
        rank(both),
    )


def seventeen():
    # Four-fiber note, complete example; fit amplitudes using common f.
    global H
    H = list(range(1, 17))
    f = 13
    U0, U1, U2, U3 = [5, 14], [7, 15], [11, 12], [10, 16]

    def triangle(b, d):
        i, j = loc(U0 + [b]), loc(U1 + [d])
        return mul([ev(j, f)], i), mul([ev(i, f)], j)

    I, J = triangle(3, 9)
    K, L = triangle(2, 6)
    R, S = mul(I, L), mul(J, K)
    assert len(gcd(R, S)) == 5
    R, S = loc([3, 6]), loc([9, 2])
    R, S = mul([ev(S, f)], R), mul([ev(R, f)], S)
    assert mul(I, L, S) == mul(J, K, R)
    matrix(I, J, R, S, U3, "F17 complete F")
    matrix(K, L, S, R, U2, "F17 complete G")


def named():
    global H
    w = next(
        pow(i, (p - 1) // 16, p)
        for i in range(2, 100)
        if pow(i, (p - 1) // 2, p) == p - 1
    )
    H = [pow(w, i, p) for i in range(16)]
    assert len(set(H)) == 16
    # Cubic three-fiber control from quarter-three-heads-32-fibers.md.
    i, j = loc([H[k] for k in (0, 1, 8)]), loc([H[k] for k in (2, 9, 10)])
    I, J = mul(i, [ev(j, H[3])]), mul(j, [ev(i, H[3])])
    t, u = H[4], H[6]
    a, b = [ev(I, s) * pow(ev(J, s), -1, p) % p for s in (t, u)]
    matrix(
        I,
        J,
        trim([a * u - b * t, b - a]),
        trim([u - t]),
        [t, u],
        "P1 cubic with two moving contacts",
    )
    # Stronger arithmetic control: rank after enforcing the moving condition
    # on the three-dimensional fixed space and evaluating on a synthetic graph.
    for m in (9, 21, 41):
        for r in (1, 2):
            h0 = (m - 1) // 2
            R = [1] * r + [2]
            S = [2] * r + [1]
            T = [3] + [0] * (m - 1) + [1]
            Z0 = [4] + [0] * (5 * m + 4 - 1) + [1]

            def lift(f, k, Y, Z):
                return add(
                    *(mul([a], *([Y] * j + [Z] * (k - j))) for j, a in enumerate(f))
                )

            rows = []
            join = []
            for f, g, a in basis():
                fx = lift(f, 3, R, S)
                image = sub(lift(g, 5, T, [1]), mul(Z0, lift(a, 5, T, [1])))
                for j in range(h0 + 1):
                    row = [0] * j + fx
                    rows.append(row)
                    join.append(
                        row + [0] * (h0 + 3 * r + 1 - len(row)) + [0] * j + image
                    )
            assert rank(join) == len(join)
            lower = 2 * (h0 + 1) - 3 * r
            assert len(rows) - rank(rows) >= lower
            print(
                "synthetic graph",
                m,
                "ratio degree",
                r,
                "dimension",
                len(rows) - rank(rows),
                "lower",
                lower,
            )
    assert p > 100 * N * N and N == 4 * D + 4
    h = (D - 1) // 2
    assert 2 * h - 2 < D and 2 * h - 2 + D < 2 * D - 2
    for pattern, rho, delta in [
        ("complete", 2, 1),
        ("missing", 2, 0),
        ("triple", 1, 0),
    ]:
        dim = 12 * (h + 1) - 9 * (h + 1) - (h + 3 * rho + 1)
        c = dim - 1 - (h + 5 * D + N + D - (10 * D - delta))
        assert c == h - 3 - 3 * rho - delta
        overlap = 2 * rho - 2
        triangles = {"complete": 4, "missing": 2, "triple": 3}[pattern]
        print(
            pattern,
            "all triangles union >=",
            triangles * c - (triangles - 1) * overlap,
            "dimension floor",
            dim,
            "c >=",
            c,
            "union >=",
            2 * c - overlap,
            "slope additive cost",
            4 + delta + 4 * rho,
        )


if __name__ == "__main__":
    p = 17
    seventeen()
    p = P1
    named()


def connection():
    n = 2**30
    d = n // 4 - 1
    p = 2**158 + 192 * n + 1
    rnd = Random(14531)

    def nz():
        return rnd.randint(1, 17)

    def add(*fs):
        return [
            sum((f[i] for f in fs if i < len(f)), F(0))
            for i in range(max(map(len, fs)))
        ]

    def mul(*fs):
        v = [F(1)]
        for f in fs:
            if isinstance(f, (F, int)):
                f = [f]
            w = [F(0)] * (len(v) + len(f) - 1)
            for i, a in enumerate(v):
                for j, b in enumerate(f):
                    w[i + j] += a * b
            v = w
        return v

    def sub(f, g):
        return add(f, mul(-1, g))

    def der(f):
        return [i * f[i] for i in range(1, len(f))]

    def order(f):
        return next((i for i, a in enumerate(f) if a), 10**6)

    def ratio(f, g):
        assert order(f) >= order(g) and order(g) < 10**6
        return F(0) if order(f) > order(g) else f[order(f)] / g[order(g)]

    # x=1+t. Choose I,J,R first. Determine b exactly through first order
    # by dividing the binomial series by the quartic, independently of E.
    def local(site, e=1):
        R = [F(nz() + 1), F(nz()), F(nz())]
        r, r1, _r2 = R
        J = [F(nz()), F(nz()), F(nz())]
        delta = [F(0)] * e + [F(nz()), F(nz())]
        if site == "inf":
            I, J = J, delta
        if site == "zero":
            I = delta
        if site == "one":
            I = add(J, delta)
        if site == "move":
            if e == 1 and delta[1] == r1:
                delta[1] += 1
            I = mul(J, add([r], delta))
        L = sub(I, mul(R, J))
        W = sub(mul(der(I), J), mul(I, der(J)))
        assert order(W) == e - 1
        P = mul(I, J, sub(I, J), L)
        assert order(P) == 1
        b = F(n, P[1])
        bp = (comb(n, 2) - b * P[2]) / P[1]
        # Compute W E, using the actual polynomial I,J jets.
        U = 5 - 5 * r - r * r
        V = 1 + 5 * r - 5 * r * r
        w = -1 + 7 * r - r * r
        u = add(mul(3 * V, I), mul(-(1 + r) * U, J))
        v = add(mul(-(1 + r) * V, I), mul(3 * r * U, J))
        Q = add(mul(u, I), mul(v, J))
        K = add(mul(U, J, J), mul(-w - U, I, J))
        # Only constant term of coefficients needed for residue or regular value.
        WE = add(
            mul(W, add(mul(u, der(I)), mul(v, der(J)), mul(r1, K))),
            mul(F(1, 6), Q, add(der(W), mul(2 * bp / b - (n - 1), W))),
        )
        if site != "move":
            assert WE[0] == 0, (site, WE[0])
            return
        h = (
            -6
            * r
            * (r - 1)
            / (r1 * 9 * r * (1 - r) * (1 - r + r * r))
            * ratio(mul(L, WE), mul(W, I, J, sub(I, J)))
        )
        assert h == e - 1, (e, h)

    for k in range(12):
        for site in ["zero", "one", "inf"]:
            local(site)
        for e in range(1, 10):
            local("move", e)
    print("PASS 36 fixed jets and 108 moving jets at x=1 over Q with n=2^30")

    # Degree-bounded interpolation checks on a small integer grid over Q.
    def quad(r, z):
        U, V = 5 - 5 * r - r * r, 1 + 5 * r - 5 * r * r
        return (3 * V * z - (1 + r) * U) * z + (-(1 + r) * V * z + 3 * r * U)

    for r in range(-7, 8):
        assert quad(r, r) == 9 * r * (1 - r) * (1 - r + r * r)
    for z in range(-4, 5):
        assert quad(0, z) == 3 * z * (z - 2)
        dr = (8 * (quad(1, z) - quad(-1, z)) - (quad(2, z) - quad(-2, z))) / F(12)
        assert dr == 3 * (5 * z * z - 2 * z + 5)

    assert p > 100 * n * n
    for rho, delta in [(2, 1), (2, 0), (1, 0)]:
        print("including moving critical points", d - 4 - 4 * rho - 2 * delta)
        assert d - 4 - 4 * rho - 2 * delta >= 268435441
    # At the exchanged pole R=k/t, J/I=s*t, check the leading coefficient.
    for k in (1, 2, 3, -5):
        for slope in (1, 2, -7):
            r = [F(0), F(k)]
            # Ascending powers of 1/t, y=slope*t. Evaluate after division by t.
            U = add([5], mul(-5, r), mul(-1, r, r))
            V = add([1], mul(5, r), mul(-5, r, r))
            w = add([-1], mul(7, r), mul(-1, r, r))
            first = mul(-slope, [1, k], V)
            second = mul(k * slope, [0, 1], add(w, U))
            assert add(first, second)[3] == 3 * k**3 * slope
    print("PASS exceptional pole coefficients")


if __name__ == "__main__":
    connection()
