#!/usr/bin/env python3
"""Exact controls for the full-discriminant loss theorem and its guard failures.

All polynomial arithmetic is over QQ. These controls complement the universal
Lean theorem; no small-field pattern is extrapolated to a production prime.
"""

from itertools import product
import resource
import sympy as sp

resource.setrlimit(resource.RLIMIT_AS, (4 * 1024**3, 4 * 1024**3))
X, Z, Y, H, T = sp.symbols("X Z Y H T")


def shifted_poly(f, x, u, v):
    return sp.Poly(f.subs({X: x + H, Y: u + v * Z + T}, simultaneous=True), H, T, Z)


def local_poly_order(shifted):
    assert not shifted.is_zero
    return min(i + j for (i, j, _), coefficient in shifted.terms() if coefficient)


def order(f, x, u, v):
    return local_poly_order(shifted_poly(f, x, u, v))


def multiplicity(f, x):
    shifted = sp.Poly(f.subs(X, x + H), H, Z)
    return min(i for (i, _), coefficient in shifted.terms() if coefficient)


def weight(f, d):
    return max(i + d * b for (i, _, b), coefficient in sp.Poly(f, X, Z, Y).terms() if coefficient)


def disc_order(b, r):
    return r * (r - 1) if r <= b else (2 * b - 2) * r - b * (b - 1)


def verify_polynomials():
    cases = local = inequalities = reserves = 0
    # Eisenstein in Z+1, followed by an invertible value translation.
    # The content factor tests the saturated-order branch r>b as well.
    for b, c, content in product(range(2, 5), range(1, 5), range(3)):
        sites = (-1, 0, 1, 2)
        locator = X * (X - 1)
        U, V = X**2 + 1, X - 1
        irreducible = sp.expand((Y - U - Z * V) ** b - locator**c * (Z + 1))
        f = sp.expand(locator**content * irreducible)
        D = sp.discriminant(f, Y)
        expected = (
            (-1) ** (b * (b - 1) // 2 + b - 1)
            * b**b
            * (locator**c * (Z + 1)) ** (b - 1)
            * locator ** (content * (2 * b - 2))
        )
        assert sp.expand(D - expected) == 0 and D != 0
        shifted = [shifted_poly(f, x, U.subs(X, x), V.subs(X, x)) for x in sites]
        rs = list(map(local_poly_order, shifted))
        predicted = [content + min(b, c) if x in (0, 1) else 0 for x in sites]
        assert rs == predicted
        for x, r in zip(sites, rs):
            assert disc_order(b, r) <= multiplicity(D, x)
            local += 1
        for d, e in product(range(5), range(7)):
            W = weight(f, d)
            A = (2 * b - 2) * W - b * (b - 1) * d
            loss = W + e * b - sum(rs)
            assert sum(disc_order(b, r) for r in rs) <= A
            for a in range(b):
                assert 2 * a * (W + e * b) - A - len(sites) * a * (a + 1) <= 2 * a * loss
                inequalities += 1
            assert b * (2 * e + d - len(sites)) <= 2 * loss
            for power in (1, 2, 3):
                # Independent weight and local-order computation on the power.
                if d == 2 and e == 3:
                    fp = sp.Poly(f, X, Z, Y) ** power
                    wp = max(i + d * j for (i, _, j), coefficient in fp.terms() if coefficient)
                    rp = [local_poly_order(p**power) for p in shifted]
                    assert wp == power * W and rp == [power * r for r in rs]
                    assert power * b * (2 * e + d - len(sites)) <= 2 * (
                        wp + e * power * b - sum(rp)
                    )
                    reserves += 1
        cases += 1
        if cases % 12 == 0:
            print(f"checked polynomial families {cases}/36", flush=True)
    # A reducible separable cofactor: no irreducibility assumption is needed.
    f = sp.expand((Y - X**2) * (Y - X**2 - X * (X - 1)))
    assert sp.discriminant(f, Y) != 0
    rs = [order(f, x, x**2, 0) for x in range(8)]
    for d, e in product(range(4), range(9)):
        loss = weight(f, d) + 2 * e - sum(rs)
        assert 2 * (2 * e + d - 8) <= 2 * loss
    print(
        f"polynomials={cases}, local orders={local}, supporting-line inequalities={inequalities}, repeated-power controls={reserves}"
    )


def guard_failures():
    # For every n and t<=n, Y-X^t has received order one at each of n sites.
    # At d<=t and e=n-t its loss is zero. When n-2t+d>0 the nonlinear
    # conclusion fails. Powers show why a nonzero discriminant is required.
    checked = 0
    for n in range(4, 11):
        for t in range(1, n // 2):
            d, e = 1, n - t
            f = Y - X**t
            assert weight(f, d) == t
            rs = [order(f, x, x**t, 0) for x in range(n)]
            assert rs == [1] * n and t + e - sum(rs) == 0
            assert 2 * e + d - n > 0
            assert sp.discriminant(f**2, Y) == 0
            assert [order(f**2, x, x**t, 0) for x in range(n)] == [2] * n
            checked += 1
    # Production arithmetic for the same field-uniform symbolic family.
    n, d, e = 2**30, 2**28 - 1, 531864000
    t = n - e
    assert d <= t and t + e == n and 2 * e + d - n == 258421631
    p2 = n * (2**129 + 13) + 1
    assert p2 > n and p2 // 2**128 == 2**31
    print(
        f"guard counterexamples={checked}; symbolic production linear loss=0, forbidden per-degree charge numerator={2 * e + d - n}"
    )


def price_controls():
    # Exact natural-subtraction kinks and the scaled four-corner implication.
    kinks = rectangles = 0
    for A, u, R, C, delta in product(range(6), repeat=5):
        actual = max(0, A - max(0, u * max(0, R - delta) - C))
        major = max(0, A + C - u * R) + u * delta
        assert actual <= major
        kinks += 1
    for C, U, K, V, den, scale in product(range(3), range(3), range(3), range(3), (1, 3), (1, 4)):
        b, M, T0 = 2, 7, 5
        beta, gamma = 4, 3
        alpha = max(
            0,
            max(
                -(
                    -(
                        scale * ((C + U * delta) * m - K - V * delta)
                        - den * (beta * b + gamma * delta)
                    )
                    // (den * m)
                )
                for m, delta in product((b, M), (0, T0))
            ),
        )
        for m, delta in product(range(b, M + 1), range(T0 + 1)):
            assert scale * (C + U * delta) * m <= den * (
                alpha * m + beta * b + gamma * delta
            ) + scale * (K + V * delta)
            rectangles += 1
    print(f"truncation controls={kinks}, scaled rectangle interiors={rectangles}")


if __name__ == "__main__":
    verify_polynomials()
    guard_failures()
    price_controls()
    print("PASS: exact identities and controls; universal results are the separate Lean proofs")
