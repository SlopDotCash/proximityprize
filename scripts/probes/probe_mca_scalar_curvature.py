#!/usr/bin/env python3
"""Exact field checks for mca-scalar-curvature.md. Python 3.10+, standard library."""

import argparse

if __name__ == "__main__":
    argparse.ArgumentParser(description=__doc__, allow_abbrev=False).parse_args()

from itertools import product


class Poly:
    """Polynomials in X over F_p, ascending coefficients."""

    def __init__(self, a):
        if isinstance(a, Poly):
            self.a = a.a
            return
        a = [a] if isinstance(a, int) else list(a)
        while a and a[-1] % p == 0:
            a.pop()
        self.a = tuple(x % p for x in a)

    def degree(self):
        return len(self.a) - 1

    def __bool__(self):
        return bool(self.a)

    def __eq__(self, b):
        return self.a == Poly(b).a

    def __add__(self, b):
        b = Poly(b)
        c = list(self.a) + [0] * max(0, len(b.a) - len(self.a))
        for i, t in enumerate(b.a):
            c[i] += t
        return Poly(c)

    __radd__ = __add__

    def __neg__(self):
        return Poly(-a for a in self.a)

    def __sub__(self, b):
        return self + (-Poly(b))

    def __rsub__(self, b):
        return -self + b

    def __mul__(self, b):
        b = Poly(b)
        c = [0] * (len(self.a) + len(b.a) - 1)
        for i, u in enumerate(self.a):
            if u:
                for j, v in enumerate(b.a):
                    c[i + j] += u * v
        return Poly(c)

    __rmul__ = __mul__

    def __pow__(self, e):
        assert e >= 0
        r = Poly(1)
        for _ in range(e):
            r = r * self
        return r

    def __mod__(self, b):
        c = self
        while c.degree() >= b.degree():
            u = c.a[-1] * pow(b.a[-1], -1, p) % p
            c = c - Poly([0] * (c.degree() - b.degree()) + [u]) * b
        return c

    def dx(self):
        return Poly(i * t for i, t in enumerate(self.a) if i)

    def at(self, x):
        a = 0
        for v in reversed(self.a):
            a = (a * x + v) % p
        return a


def gcd(a, b):
    while b:
        a, b = b, a % b
    return a * pow(a.a[-1], -1, p)


def corank(G):
    # matrix (U,V) -> UG+VG' with U degree<h-1, V degree<h
    h = G.degree()
    m = 2 * h - 1
    rows = []
    for f, cap in [(G, h - 1), (G.dx(), h)]:
        for i in range(cap):
            rows.append([0] * i + list(f.a) + [0] * (m - i - len(f.a)))
    r = 0
    for i in range(m):
        t = next((k for k in range(r, m) if rows[k][i]), None)
        if t is None:
            continue
        rows[t], rows[r] = rows[r], rows[t]
        w = pow(rows[r][i], -1, p)
        for k in range(r + 1, m):
            v = rows[k][i] * w % p
            if v:
                rows[k] = [(a - v * b) % p for a, b in zip(rows[k], rows[r])]
        r += 1
    return m - r


def value(F, z, P, y=0, q=0):
    # F stored as terms (coefficient in X, exponent of Z, exponent of Y).
    # Evaluate partial_Y^y partial_Z^q at a polynomial row.
    def falling(n, k):
        r = 1
        for t in range(k):
            r *= n - t
        return r

    return sum(
        (
            a * falling(j, q) * falling(k, y) * pow(z, j - q, p) * P ** (k - y)
            for a, j, k in F
            if j >= q and k >= y
        ),
        Poly(0),
    )


def curvature(F, z, P):
    def f(i, j):
        return value(F, z, P, i, j)

    assert f(0, 0) == 0
    a, b = f(1, 0), f(0, 1)
    num = -f(0, 2) * a * a + 2 * f(1, 1) * a * b - f(2, 0) * b * b
    den = a**3
    assert num and den
    return num, den


def pole_check(G, num, den, D):
    S = gcd(G, G.dx())
    assert (num * S**3) % den == 0  # local order at every geometric point
    assert num.degree() <= den.degree() + D
    if G.degree() <= 50:
        assert corank(G) == S.degree()
    return den.degree() - gcd(num, den).degree(), S.degree()


def moving(d, r):
    # F=Y^d-Y-(P^d-P+Z), z=0. Reduced H is t*(d^d*t^(d-1)-(-(d-1))^(d-1))
    # up to constants where t=P^d-P+Z, by eliminating critical points.
    P = X**r
    t = P**d - P
    F = [(1, 0, d), (-1, 0, 1), (-t, 0, 0), (-1, 1, 0)]
    num, den = curvature(F, 0, P)
    disc = d**d * t ** (d - 1) - (-(d - 1)) ** (d - 1)
    G = t * disc
    assert G.degree() == r * d * d
    if d == 3 and r == 1:
        assert -disc == (3 * X**2 - 1) ** 2 * (4 - 3 * X**2)
        assert num == -6 * X and den == (3 * X**2 - 1) ** 3
    poles, s = pole_check(G, num, den, r)
    assert poles == 3 * r * (d - 1) and s == r * (d - 1) + (r - 1)
    return poles, s


def nonmonic(d):
    # F=(X-Z)^d Y^d-X^d-Z. z=0 gives P=1.
    # G=(X-Z)(X^d+Z) has two factors meeting at X=Z=0.
    from math import comb

    F = [((-1) ** i * comb(d, i) * X ** (d - i), i, d) for i in range(d + 1)]
    F += [(-(X**d), 0, 0), (-1, 1, 0)]
    num, den = curvature(F, 0, Poly(1))
    poles, s = pole_check(X ** (d + 1), num, den, 0)
    assert poles == 2 * d and s == d
    return poles, s


def sharp(d):
    # Y^d = X^d + Z(1+X^(2d)), P=X, D=2. At both 0 and infinity the
    # reduced horizontal discriminant has order d. The derivative in the
    # infinity chart is T^2 y_ZZ(1/T). Check exact equality in both charts.
    F = [(1, 0, d), (-(X**d), 0, 0), (-1 - X ** (2 * d), 1, 0)]
    num, den = curvature(F, 0, X)
    poles, s = pole_check(X**d, num, den, 2 * d + 1)
    assert poles == 2 * d - 1 and s == d - 1
    assert num.degree() - den.degree() - 2 == poles
    assert num * (-d * d * X ** (2 * d - 1)) == (d - 1) * (1 + X ** (2 * d)) ** 2 * den


def many(d, D=4):
    # C=Y^d-Q^(d-1)Y-Z Q^d. z=t^d-t, P=tQ.
    # Each pair of extra sites for a row prescribes two different slopes.
    # D common hits force both joint polynomials to be multiples of Q.
    Q = Poly(1)
    for x in range(D):
        Q *= X - x
    F = [(1, 0, d), (-(Q ** (d - 1)), 0, 1), (-(Q**d), 1, 0)]
    M = 14 * d * d + 1
    labels = {}
    for t in range(1, p):
        z = (t**d - t) % p
        if z and (d**d * z ** (d - 1) - (-(d - 1)) ** (d - 1)) % p:
            labels[z] = t
        if len(labels) == M:
            break
    assert len(labels) == M
    for i, (z, t) in enumerate(labels.items()):
        P = t * Q
        num, den = curvature(F, z, P)
        poles, s = pole_check(Q, num, den, D)
        assert poles == s == 0
        # Independently check the closed-form implicit derivative of t.
        assert (d * t ** (d - 1) - 1) ** 3 * num == -d * (d - 1) * t ** (d - 2) * Q * den
        assert num.degree() - den.degree() == D
        for x in range(D):
            assert P.at(x) == 0
        for slope in (0, 1):
            x = D + 2 * i + slope
            assert x < p

            def line(u, t=t, z=z, slope=slope, x=x):
                return (t + slope * (u - z)) * Q.at(x) % p

            assert line(z) == P.at(x) and Q.at(x)

            # the translated constant term vanishes here but not identically
            def const(u, x=x, line=line):
                y = line(u)
                return (y**d - Q.at(x) ** (d - 1) * y - u * Q.at(x) ** d) % p

            assert const(z) == 0 and any(const(u) for u in range(d + 1))
    return M


def caps():
    count = 0
    for d in range(2, 81):
        for j in [d, d + 1, 2 * d, 10 * d, 10**6]:
            for a in [1, j // 2, j]:
                U, W = 10 * j, 4 * d
                J = (U + 1) * sum(range(W + 1))
                Jp = (U - a + 1) * sum(range(W - d + 1))
                Np = (U - a + 1) * (W - d + 1)
                assert 2 * (J - Jp) < 3 * d * Np
                b = d * (2 * j - d)
                assert d * (3 * j - 4) + (3 * d - 2) * (j - d) == 3 * b - 2 * j - 2 * d
                assert 2 * d * j - d * (d - 1) - d == b
                count += 1
    print("height and degree checks:", count)


def subgroup(q):
    for j in (4, 8, 16, 32, 64, 128):
        n, D, A = 8 * j, 2 * j - 1, 3 * j + 1
        assert q > max(j, 18 * D) and (q - 1) % n == 0 and 8 * (A - D - 1) > n
        w = next(t for g in range(2, 100) if pow(t := pow(g, (q - 1) // n, q), n // 2, q) != 1)
        grid = [pow(w, i, q) for i in range(n)]
        assert len(set(grid)) == n
        rows = [(pow(w, 3 * h + 8 * i, q), pow(w, h * j, q)) for h in range(2) for i in range(j)]
        assert len({z for z, _ in rows}) == 2 * j
        lines = [(pow(w, h * j, q), 0) for h in range(2) for _ in range(3 * j)]
        lines.extend(((y - z) % q, 1) for z, y in rows)
        for l, (z, y) in enumerate(rows):
            assert pow(y, 3, q) == pow(z, j, q)
            pos = 3 * j * (l // j)
            support = lines[pos : pos + 3 * j] + [lines[6 * j + l]]
            assert len(support) == A and all((u + z * v) % q == y for u, v in support)
            assert all(v == 0 for _, v in support[: D + 1]) and support[-1][1] == 1


def counts():
    from fractions import Fraction
    from math import comb

    # Compare the two lattice counts and the mixed leading part independently.
    tests = 0
    for d, D in product(range(1, 9), range(1, 5)):
        for delta, j in product([d * D, (3 * d * D - 1) // 2], [d, d + 1, 5 * d, 10**5]):
            V = 6 * d * delta * j - 3 * d * d * (D * j + delta) + 2 * D * d**3
            L = 2 * d * delta - D * d * d
            assert d * d * D <= L < 2 * d * d * D and 0 < 2 * V < (12 * d * d * j - 5 * d**3) * D
            for dim, lead in [(2, L), (3, V)]:
                terms = [
                    sum(
                        (i * delta - D * c + 1) * (i * j - c + 1) ** (dim - 2)
                        for c in range(i * d + 1)
                    )
                    for i in range(dim + 1)
                ]
                assert (
                    sum((-1) ** (dim - i) * comb(dim, i) * a for i, a in enumerate(terms)) == lead
                )
            for beta in (0, V // 2, V):
                # H(2t,t) - H(2t-1,t-2) difference slope, doubled.
                values = []
                for t in (10, 11):
                    n, m = 2 * t + 97, t
                    values.append(
                        V * (n**2 - (n - 1) ** 2) + 2 * beta * (n * m - (n - 1) * (m - 2))
                    )
                assert values[1] - values[0] == 2 * (2 * V + 5 * beta) <= 14 * V
            tests += 1
    print("sparse degree checks", tests)

    n = 2**30
    p = 52435875175126190479447740508185965837690552500527637822603658699938581184513
    subgroup(65537)
    subgroup(p)
    budget = p // 2**128
    for den, A in zip((2, 4, 8, 16), (553650580, 281018368, 146800640, 73400320), strict=True):
        D = n // den - 1
        for m in [3, 100, 10**6]:
            K = max(14 * m, 8 * m + Fraction(2 * m * n + min(24 * m**3, 54 * m * m) * D, A - D))
            ceiling = int((budget - m * (n - A + 1)) / K)
            unit = 10 ** (len(str(ceiling)) - 2)
            J = ceiling // unit * unit
            assert p > max(J, 2 * m**2 * D)
            assert m * (n - A + 1) + J * K <= budget < m * (n - A + 1) + (J + unit) * K
            print(den, A, m, J // unit, len(str(unit)) - 1)


if __name__ == "__main__":
    assert __debug__
    caps()
    for p in [1009, 65537, 2**31 - 1, 2**61 - 1, 2**127 - 1]:
        X = Poly([0, 1])
        cubic = moving(3, 1)
        cases = [moving(d, r) for d, r in product(range(3, 9), range(1, 4))]
        other = [nonmonic(d) for d in range(3, 9)]
        for d in range(2, 11):
            sharp(d)
        print(
            "p",
            p,
            "cubic (pole degree, corank)",
            cubic,
            "moving checks",
            len(cases),
            "nonmonic checks",
            len(other),
            "many-row counts",
            [many(d) for d in (3, 4, 5)],
        )
    counts()
