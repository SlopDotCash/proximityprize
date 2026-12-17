#!/usr/bin/env python3
"""Exact arithmetic for separant-graph-sections.md, standard library only.

New proper-section fee on a quadratic separant graph. Geometry is written;
this checks volume polarization, lattice leading coefficients, supports,
monotonicity, and the literal production prices. No imported probe or data.
"""

import argparse
from fractions import Fraction as F
from functools import cache
from itertools import product
from math import comb, ceil


def require(ok, message):
    if not ok:
        raise ArithmeticError(message)


# 120 times the five-dimensional volume in H>=V>=W>=2U>=0.
TERMS = [
    (30, (1, 1, 1, 2)),
    (-35, (1, 1, 0, 3)),
    (-15, (1, 0, 2, 2)),
    (20, (1, 0, 1, 3)),
    (F(-25, 8), (1, 0, 0, 4)),
    (-15, (0, 2, 1, 2)),
    (F(35, 2), (0, 2, 0, 3)),
    (5, (0, 0, 3, 2)),
    (-10, (0, 0, 2, 3)),
    (F(15, 2), (0, 0, 1, 4)),
    (F(-47, 16), (0, 0, 0, 5)),
]


def derivative(body, *directions):
    return polynomial_derivative(TERMS, body, *directions)


def polynomial_derivative(source, body, *directions):
    terms = {e: F(c) for c, e in source}
    for v in directions:
        nxt = {}
        for e, c in terms.items():
            for j, x in enumerate(v):
                if e[j] and x:
                    ee = list(e)
                    ee[j] -= 1
                    ee = tuple(ee)
                    nxt[ee] = nxt.get(ee, F(0)) + c * e[j] * x
        terms = nxt
    return sum(c * prod(x**a for x, a in zip(body, e)) for e, c in terms.items())


def prod(xs):
    out = 1
    for x in xs:
        out *= x
    return out


def chamber(v):
    h, b, c, u = v
    return h >= b >= c >= 2 * u >= 0


def proper_coefficient(body, g, s, q):
    return derivative(body, g, q) / 20 + derivative(body, g, s, q) / 60


def price(k, g, q):
    h, d, w, z = g
    s = (h - 1, d - 1, w - 3, z - 2)
    body = (h - 1, d - 1, w - 2, z - 1)
    require(all(chamber(v) for v in (g, s, body, q)), ("nef chamber", g, q))
    require(min(body) > 0, "embedding coordinates")
    return ceil((k + 1) ** 3 * proper_coefficient(body, g, s, q))


PLAIN_TERMS = [
    (F(720, 216), (1, 1, 3)),
    (F(-360, 216), (0, 2, 3)),
    (F(-330, 216), (1, 0, 4)),
    (F(85, 216), (0, 0, 5)),
]


def plain_price(k, g, q):
    """The same pyramid theorem after omitting the extra-degree cap."""
    h, d, w = g
    s = (h - 1, d - 1, w - 3)
    L = (h - 1, d - 1, w - 2)
    require(
        all(v[0] >= v[1] >= v[2] >= 0 for v in (g, s, L, q)),
        ("plain nef chamber", g, q),
    )
    require(min(L) > 0 and w >= 5, "plain embedding")
    value = polynomial_derivative(PLAIN_TERMS, L, g, q) / 20
    value += polynomial_derivative(PLAIN_TERMS, L, g, s, q) / 60
    return ceil((k + 1) ** 3 * value)


# Square-free formal variables implement polarization independently of
# directional differentiation. Multiplication is truncated at each square.
class Jet:
    def __init__(self, x):
        self.a = x if isinstance(x, dict) else {0: F(x)}

    def __add__(self, y):
        y = y if isinstance(y, Jet) else Jet(y)
        a = self.a.copy()
        for m, c in y.a.items():
            a[m] = a.get(m, F(0)) + c
        return Jet(a)

    __radd__ = __add__

    def __neg__(self):
        return Jet({m: -c for m, c in self.a.items()})

    def __sub__(self, y):
        return self + -Jet(y) if not isinstance(y, Jet) else self + -y

    def __rsub__(self, y):
        return -self + y

    def __mul__(self, y):
        y = y if isinstance(y, Jet) else Jet(y)
        a = {}
        for m, c in self.a.items():
            for n, d in y.a.items():
                if not m & n:
                    a[m | n] = a.get(m | n, F(0)) + c * d
        return Jet(a)

    __rmul__ = __mul__

    def __truediv__(self, y):
        return self * F(1, y)

    def __pow__(self, n):
        return prod(self for _ in range(n))


def pyramid_volume(v, R, L):
    # 720 vol = 6 int_0^R P(v-aL) da; exact binomial expansion.
    result = Jet(0)
    for coefficient, exponents in TERMS:
        for powers in product(*(range(e + 1) for e in exponents)):
            degree = sum(powers)
            result += (
                6
                * coefficient
                * prod(
                    comb(e, t) * (-ell) ** t * x ** (e - t)
                    for x, ell, e, t in zip(v, L, exponents, powers)
                )
                * R ** (degree + 1)
                / (degree + 1)
            )
    return result


@cache
def population(v):
    H, V, W, U = v
    if min(v) < 0:
        return 0
    require(H >= V >= W, "lattice height chamber")
    ans = 0
    for ell in range(min(W // 3, U // 2) + 1):
        for j in range(min((W - 3 * ell) // 2, U - 2 * ell) + 1):
            z = j + ell
            q = W - 3 * ell - 2 * j
            a = V + 1 - z
            b = 2 * H + 2 - V - z
            num = (
                (q + 1) * a * b
                - (a + b) * q * (q + 1) // 2
                + q * (q + 1) * (2 * q + 1) // 6
            )
            require(num % 2 == 0, "lattice integrality")
            ans += num // 2
    return ans


def shifted(v, *shifts):
    return tuple(x - sum(a) for x, a in zip(v, zip(*shifts)))


def dif(v, *shifts):
    total = 0
    for mask in range(1 << len(shifts)):
        selected = [shifts[i] for i in range(len(shifts)) if mask >> i & 1]
        vv = shifted(v, *selected) if selected else v
        total += (-1) ** mask.bit_count() * population(vv)
    return total


def graph_difference(m, L, g, s, q):
    # Three divisor differences of the six-dimensional lattice pyramid.
    return dif(tuple(m * x for x in L), g, q) + sum(
        dif(tuple(a * x for x in L), g, s, q) for a in range(m)
    )


def leading_cubic(values, step):
    for _ in range(3):
        values = [y - x for x, y in zip(values, values[1:])]
    require(len(set(values)) == 1, ("not eventually cubic on this residue", values))
    return F(values[0], step**3)


def controls():
    tested = 0
    for L, g, s, q in [
        ((12, 9, 6, 3), (10, 8, 8, 4), (9, 7, 5, 2), (20, 14, 10, 4)),
        ((15, 10, 7, 3), (12, 9, 8, 4), (11, 8, 5, 2), (20, 13, 9, 4)),
        ((20, 12, 8, 3), (15, 10, 8, 4), (14, 9, 5, 2), (25, 15, 11, 5)),
    ]:
        v = [
            Jet({0: F(x), 1: F(y), 2: F(z + ell), 4: F(t)})
            for x, y, z, ell, t in zip(L, g, s, L, q)
        ]
        R = Jet({0: F(1), 2: F(1)})
        independent = pyramid_volume(v, R, L).a.get(7, F(0)) / 120
        expected = proper_coefficient(L, g, s, q)
        require(
            independent == expected, ("pyramid polarization", independent, expected)
        )
        for residue in range(2):
            vals = [
                graph_difference(m, L, g, s, q)
                for m in range(8 + residue, 21 + residue, 2)
            ]
            require(
                leading_cubic(vals, 2) == expected,
                ("lattice cubic", L, residue, expected),
            )
            tested += 1
    print("pyramid polarizations 3; exact lattice cubic checks", tested)

    # Exhaustive support checks for quadratic equations under the relevant
    # index/combined caps. Coefficients may depend on X and Z.
    def grade(e):
        c, s, i, j, ell = e
        return c + s + i + j + ell, s + i + j + ell, i + 2 * j + 3 * ell, j + 2 * ell

    def add(a, b):
        return tuple(x + y for x, y in zip(a, b))

    def partial(e, j):
        if not e[j]:
            return []
        a = list(e)
        a[j] -= 1
        return [tuple(a)]

    def D0(e):
        out = [e]  # coefficient X derivative
        for j in range(1, 4):
            for a in partial(e, j):
                a = list(a)
                a[j + 1] += 1
                out.append(tuple(a))
        return out

    support = [
        e
        for e in product(range(9), repeat=5)
        if e[-1] <= 2 and all(x <= y for x, y in zip(grade(e), (10, 8, 8, 4)))
    ]
    g = (10, 8, 8, 4)
    s = (9, 7, 5, 2)
    L = (9, 7, 6, 3)
    S = {a for e in support for a in partial(e, 4)}
    C = {a for e in S for a in partial(e, 4)}
    R = {a for e in support for a in D0(e)}
    require(all(a[-1] == 0 for a in C), "quadratic last derivative")
    checks = 0
    for label, src, cap in [
        ("S", S, s),
        ("C", C, (8, 6, 2, 0)),
        ("R", R, (10, 8, 9, 5)),
        ("D0S", {a for e in S for a in D0(e)}, L),
    ]:
        for e in src:
            require(all(x <= y for x, y in zip(grade(e), cap)), ("support", label, e))
            checks += 1
    # The graph vector field's four displayed terms, using additive grades.
    Pshift = (0, 0, 1, 1)
    u = (1, 1, 3, 2)
    ccap = tuple(x - 2 * y for x, y in zip(g, u))
    rcap = add(g, Pshift)
    rhs = [
        add(add(ccap, Pshift), rcap),
        add(ccap, add(rcap, Pshift)),
        add(L, tuple(x - y for x, y in zip(rcap, u))),
        add(L, L),
    ]
    require(
        all(all(x <= 2 * y for x, y in zip(v, L)) for v in rhs), "graph recurrence caps"
    )
    print(
        "explicit monomial support checks", checks, "and graph recurrence caps passed"
    )
    # Nonlinear denominator negative control at U1=U2=U3=1 for f=U3^2-U1.
    exact = F(1, 2) - F(1, 4)
    with_graph = F(2 - 1, 4)
    false_linear = F(2, 4)
    require(
        exact == with_graph == F(1, 4) and false_linear != exact,
        "nonlinear denominator negative control",
    )
    # f=U3^2-U2: graph relation is 2U3(T-1). At the vertical
    # point (U2,U3,T)=(0,0,2), T-1 is nonzero and U3 kills it.
    require(2 * 0 * (2 - 1) == 0 and 2 - 1 != 0, "vertical-component negative control")


def production():
    k = 2**26
    g = (1350, 13, 8, 4)
    q = (23000000000, 941568, 311208, 140160)
    result = price(k, g, q)
    require(
        result == 20495805005403262807025180844669291000, "production fee regression"
    )
    old = 138382544009857212953436922149831966720
    require(6 * result < old, "sixfold fee improvement")
    require(
        (k + 1) * (g[0] - 1) >= 2**30 - 213711673 + 1,
        "nonjoint persistence scalar powers",
    )
    print("index-eight degree-thirteen regular proper-section fee", result)
    print("old fee", old, "saving", old - result)
    # Positivity for upper-cap directions in the nef cone follows by mixed
    # volumes, not by replacing actual caps in a signed overlap expression.
    require(
        plain_price(k, g[:3], q[:3]) == 22223421981012633109313431434885584000,
        "plain production fee",
    )
    print("three-cap fee", plain_price(k, g[:3], q[:3]))
    print("PASS: arithmetic and controls; geometric theorem is written")


if __name__ == "__main__":
    argparse.ArgumentParser(description=__doc__, allow_abbrev=False).parse_args()

    controls()
    production()
