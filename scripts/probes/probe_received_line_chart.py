#!/usr/bin/env python3
"""Independent exact chart/order tests in small characteristic.

Includes coordinate and scalar content, repeated factors, weight slack, d=0,
zero contact, and the excluded chart-center boundary. These tests supplement,
not replace, ReceivedLineSurfaceChart.receivedOrder_surfaceChart.
"""

from itertools import product
import sympy as S

X, Y, Z = S.symbols("X Y Z")


def poly(expr, p):
    return S.Poly(S.expand(expr), X, Y, Z, modulus=p)


def weight(f, d):
    return max(i + d * j for (i, j, k), a in f.terms())


def chart(f, c, W, d, p):
    assert W >= weight(f, d)
    return poly(
        sum(
            int(a) * X ** (W - i - d * j) * (1 + c * X) ** i * Y**j * Z**k
            for (i, j, k), a in f.terms()
        ),
        p,
    )


def order(f, x, u, v, p):
    g = poly(f.as_expr().subs({X: X + x, Y: Y + u + Z * v}, simultaneous=True), p)
    assert not g.is_zero
    return min(i + j for (i, j, k), a in g.terms())


def main():
    count = 0
    for p in (2, 3, 5, 7):
        factors = [Y - X - Z, Y * Y - X * Z + Z * Z, X - 1, Z + 1]
        # A repeated nonlinear factor, coordinate content and scalar content
        # are all present among these cases, including inseparable fibers.
        exponents = [
            (1, 0, 0, 0),
            (2, 0, 0, 0),
            (3, 0, 1, 1),
            (0, 1, 0, 0),
            (0, 2, 1, 0),
            (1, 1, 0, 1),
            (2, 1, 1, 1),
        ]
        for ee in exponents:
            f = poly(S.prod(q**e for q, e in zip(factors, ee)), p)
            for d, slack, c in product(range(3), range(2), range(min(p, 2))):
                W = weight(f, d) + slack
                g = chart(f, c, W, d, p)
                for x in range(p):
                    if x == c:
                        continue
                    beta = pow((x - c) % p, -1, p)
                    scale = pow(beta, d, p)
                    for u, v in ((0, 0), (1, 0), (x, 1)):
                        old = order(f, x, u, v, p)
                        new = order(g, beta, scale * u % p, scale * v % p, p)
                        assert old == new, (p, ee, d, c, x, u, v, old, new)
                        count += 1
    # The center itself cannot be assigned a finite reciprocal coordinate.
    # For F=X-c, W=1, the chart is constant 1, so finite local order is lost.
    for p in (2, 3, 5, 7):
        f = poly(X - 1, p)
        g = chart(f, 1, 1, 0, p)
        assert g.as_expr() == 1 and order(f, 1, 0, 0, p) == 1
        assert order(g, 0, 0, 0, p) == 0
    joint = 0
    for p in (2, 3, 5, 7):
        f = poly(Y - X - Z, p)
        g = poly(Y * Y - X * Z + Z * Z, p)
        for d in range(3):
            sites = list(range(min(p, 4)))
            n = len(sites)

            def defect(h):
                b = h.degree(Y)
                return (n - d) * b + weight(h, d) - sum(order(h, x, x, 1, p) for x in sites)

            for k, h in ((2, 3), (3, 2), (1, 4)):
                q = poly(f.as_expr() ** k * g.as_expr() ** h * (X - 1) ** 2 * (Z + 1), p)
                comp = poly(f.as_expr() ** h * g.as_expr() ** k * (X + 1), p)
                td = lambda z: max(j + k for (i, j, k), a in z.terms())
                assert f.degree(Y) + g.degree(Y) <= q.degree(Y)
                assert td(f) + td(g) <= td(comp)
                assert weight(f, d) + weight(g, d) <= weight(q, d)
                assert 0 <= defect(f) + defect(g) <= defect(q)
                assert defect(q) == k * defect(f) + h * defect(g) + defect(
                    poly((X - 1) ** 2 * (Z + 1), p)
                )
                joint += 1
    print(
        f"PASS: {count} exact chart transports, four excluded-center counterexamples, {joint} repeated-parent joint budgets."
    )


if __name__ == "__main__":
    main()
