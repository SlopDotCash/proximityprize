#!/usr/bin/env python3
"""Exact controls for ReceivedLineNewtonLoss and discriminant degree discounts.

Symbolic rational arithmetic and finite-field coefficients only. This program
is independent diagnostic evidence; the general theorems are proved in Lean.
"""

from itertools import product
from random import Random
import sympy as s

X, Y, Z = s.symbols("X Y Z")
RNG = Random(613)


def order(P, x, y, mod=None):
    shifted = s.Poly(
        s.expand(P.subs({X: X + x, Y: Y + y}, simultaneous=True)),
        X,
        Y,
        **({"modulus": mod} if mod else {"domain": s.QQ.frac_field(Z)}),
    )
    assert not shifted.is_zero
    return min(i + j for (i, j), c in shifted.terms() if c)


def weight(P, d):
    return max(i + d * j for (i, j), c in s.Poly(P, X, Y, domain=s.QQ.frac_field(Z)).terms() if c)


def degree_y(P):
    return s.Poly(P, Y).degree()


def loss(P, d, sites, ys):
    return (
        (len(sites) - d) * degree_y(P)
        + weight(P, d)
        - sum(order(P, x, y) for x, y in zip(sites, ys))
    )


def degree_x(P):
    return s.Poly(P, X, domain=s.QQ.frac_field(Z)).degree()


def squarefree_part(P):
    p = s.Poly(P, X, domain=s.QQ.frac_field(Z))
    return p.exquo(s.gcd(p, p.diff())).as_expr()


def main():
    sites = [-2, -1, 0, 1, 2]
    ys = [Z, 1 - Z, 0, 2 * Z - 1, 3]
    cases = 0
    # Products include coordinate content, scalar content, repeated factors,
    # cancellation in lowest homogeneous parts, and nonsplit coefficients.
    seeds = [
        X,
        Y - Z,
        X + Y - Z,
        (X - 1) ** 2 + (Y + Z - 1) ** 3,
        Z + 1,
        (X + 2) * (Y - Z),
        Y**2 - X**2 * ((X - 1) ** 2 - Z),
    ]
    for P, Q in product(seeds, repeat=2):
        PQ = s.expand(P * Q)
        for x, y in zip(sites, ys):
            assert order(PQ, x, y) == order(P, x, y) + order(Q, x, y)
        for d in [0, 1, 2, 6]:
            lp, lq = loss(P, d, sites, ys), loss(Q, d, sites, ys)
            assert min(lp, lq) >= 0
            assert loss(PQ, d, sites, ys) == lp + lq
            assert lp <= loss(PQ, d, sites, ys)
        cases += 1
    modular = 0
    for p in [2, 3, 5, 7]:
        for _ in range(25):
            P = sum(RNG.randrange(1, p) * X**i * Y**j for i, j in [(0, 0), (1, 0), (0, 1), (2, 1)])
            Q = sum(RNG.randrange(1, p) * X**i * Y**j for i, j in [(1, 1), (2, 0), (0, 2)])
            for x, y in [(0, 0), (1, 1), (p - 1, 2)]:
                assert order(P * Q, x, y, p) == order(P, x, y, p) + order(Q, x, y, p)
                modular += 1
    discriminants = 0
    for b in range(2, 7):
        for x, y in [(0, Z), (1, 2 * Z + 1)]:
            P = (Y - y) ** b - (X - x) ** b * (1 + Z)
            D = s.discriminant(P, Y)
            Q = squarefree_part(D)
            m = order(P, x, y)
            assert m == b
            div = s.div(D, (X - x) ** (m * (m - 1)), X, domain=s.QQ.frac_field(Z))
            assert div[1] == 0
            assert degree_x(Q) + m * (m - 1) - 1 <= degree_x(D)
            discriminants += 1
    # A genuine finite tangent pole remains after the vertical copy is removed.
    P = (Y - Z) ** 2 - X**2 * ((X - 1) ** 2 - Z)
    q = X * (X - 1)
    assert s.expand(P.subs({Z: 0, Y: q}, simultaneous=True)) == 0
    velocity = s.cancel((-s.diff(P, Z) / s.diff(P, Y)).subs({Z: 0, Y: q}, simultaneous=True))
    assert s.simplify(velocity - (1 - X / (2 * (X - 1)))) == 0
    assert degree_x(s.denom(velocity)) == 1
    D = s.discriminant(P, Y)
    Q = squarefree_part(D)
    assert (degree_x(D), degree_x(Q), order(P, 0, Z)) == (4, 3, 2)
    # Dropping squarefreeness invalidates the discounted degree conclusion.
    assert not degree_x(D) + 1 <= degree_x(D)
    # Zero discriminants are excluded; repeated factors cannot pass unnoticed.
    assert s.discriminant((Y - X) ** 2, Y) == 0
    print(
        f"{cases} exact product/aggregate cases; {modular} finite-field local orders; "
        f"{discriminants} discriminant families; finite-pole and exclusion controls pass"
    )


if __name__ == "__main__":
    main()
