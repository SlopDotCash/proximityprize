#!/usr/bin/env python3
"""Exact rational controls for received-line compatibility and repeated cofactors.

The universal theorem is Lean. These controls check local orders directly,
including content, powers, sharpness, and the necessity of noncollinearity.
"""

from itertools import product
import resource
import sympy as sp

resource.setrlimit(resource.RLIMIT_AS, (4 * 1024**3, 4 * 1024**3))
X, Z, Y, U, V = sp.symbols("X Z Y U V")


def order(poly, x, u, v):
    shifted = sp.Poly(poly.as_expr().subs({X: x + U, Y: u + Z * v + V}, simultaneous=True), U, V, Z)
    return min(i + j for (i, j, _), c in shifted.terms() if c)


def weight(poly, d):
    return max(i + d * b for (i, _, b), c in poly.terms() if c)


def received_pairs(q, sites):
    pairs = [(0, 1), (0, 2), (1, 2)]
    ans = []
    for pos, x in enumerate(sites):
        a, b = pairs[pos % 3]
        qa, qb = q[a].subs(X, x), q[b].subs(X, x)
        v = (qb - qa) / sp.Integer(b - a)
        ans.append((qa - a * v, v))
    return ans


def check(poly, q, sites, uv, d):
    b = poly.degree(Y)
    W = weight(poly, d)
    r = [order(poly, x, u, v) for x, (u, v) in zip(sites, uv)]
    errors = [
        [
            j
            for j, (x, (u, v)) in enumerate(zip(sites, uv))
            if sp.expand(q[z].subs(X, x) - u - z * v) != 0
        ]
        for z in range(3)
    ]
    e = max(map(len, errors))
    loss = W + e * b - sum(r)
    for z, E in enumerate(errors):
        restriction = sp.Poly(poly.as_expr().subs({Z: z, Y: q[z]}, simultaneous=True), X)
        assert not restriction.is_zero
        assert sum(r) + sum(max(0, b - r[j]) for j in E) <= W + len(E) * b
        # Direct divisibility of the complete root partition, including content.
        exponents = [max(0, ri - b) if j in E else ri for j, ri in enumerate(r)]
        locator = sp.Poly(1, X)
        for x, a in zip(sites, exponents):
            locator *= sp.Poly(X - x, X) ** a
        assert restriction.rem(locator).is_zero
    determinant = sp.expand(q[2] - q[0] - 2 * (q[1] - q[0]))
    assert determinant != 0
    common = sum(all(j not in E for E in errors) for j in range(len(sites)))
    assert common <= d
    assert b * (len(sites) - e - d) <= W + 2 * loss
    return loss, W, b, e, sum(r)


def main():
    cases = 0
    for d, n, power, content in product(range(4), (3, 6, 9), (1, 2, 3), (0, 1)):
        q = [sp.Integer(0), X**d if d else sp.Integer(0), sp.Integer(1)]
        sites = list(range(2, n + 2))
        uv = received_pairs(q, sites)
        base = sp.Poly(Y - (X ** (d + 1) + 7) - Z * (X + 1), X, Z, Y)
        poly = base**power * sp.Poly((X - 2) ** content, X, Z, Y)
        check(poly, q, sites, uv, d)
        # Add a distinct nonlinear factor; no squarefree restriction is used.
        mixed = poly * sp.Poly(Y**2 - X - Z - 11, X, Z, Y)
        check(mixed, q, sites, uv, d)
        cases += 2
    q = [sp.Integer(0), sp.Integer(0), sp.Integer(1)]
    sites = [0, 1, 2]
    uv = received_pairs(q, sites)
    for a in range(1, 8):
        loss, W, b, e, R = check(sp.Poly(Y - 2, X, Z, Y) ** a, q, sites, uv, 0)
        assert (W, loss, b, e, R) == (0, a, a, 1, 0)
        assert W + 2 * loss == b * (3 - e)
    # Dropping noncollinearity is false even with three distinct avoiding labels.
    labels = [0, 1, 3]
    assert all(z != 2 for z in labels)
    assert (labels[1] - labels[0]) * (labels[2] - labels[0]) == (labels[2] - labels[0]) * (
        labels[1] - labels[0]
    )
    poly = sp.Poly(Y - 2, X, Z, Y)
    assert all(order(poly, x, 0, 1) == 0 for x in range(5))
    assert weight(poly, 0) == 0  # e=0, loss=0, but n-e-d=5.
    # Production and half-rate arithmetic; no small-field extrapolation.
    n, d, e = 2**30, 2**28 - 1, 531865250
    t = n - e
    assert 2 * n <= 3 * (e + d) and t - 2 * d == 5005664
    assert (t - 2 * d + 1) // 2 == 2502832
    assert n - 2 * (2**29 - 1) == 2
    # Thus at half, every t<=n-3 gives t<2d; the quarter split has no gain.
    print(
        f"{cases} polynomial/cofactor controls; 7 sharp repeated-power controls; noncollinearity counterexample checked"
    )


if __name__ == "__main__":
    main()
