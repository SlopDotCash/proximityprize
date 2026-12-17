#!/usr/bin/env python3
"""Exact controls for saturated discriminant and factor-height estimates.

No floating-point calculations. Symbolic cases test the algebra, not a
production field extrapolation or the unfinished population integration.
"""

from itertools import product
import sympy as s
from probe_received_line_newton import X, Y, Z, order, weight, degree_y, loss


def disc_order(b, r):
    return r * (r - 1) if r <= b else (2 * b - 2) * r - b * (b - 1)


def discounted(b, r):
    return max(0, disc_order(b, r) - 1)


def integer_checks():
    checks = 0
    for b in range(2, 81):
        for r in range(201):
            for a in range(b):
                assert 2 * a * r <= discounted(b, r) + a * (a + 1) + 1
                checks += 1
        # The first forbidden slope fails immediately in the linear tail.
        r = b + 1
        assert 2 * b * r == discounted(b, r) + b * (b + 1) + 3
    # Independent exhaustive histograms, including orders above value degree.
    histograms = 0
    for b in range(2, 6):
        for rs in product(range(8), repeat=4):
            actual = sum(discounted(b, r) for r in rs)
            for a in range(b):
                floor = max(0, 2 * a * sum(rs) - len(rs) * (a * (a + 1) + 1))
                assert floor <= actual
            histograms += 1
    return checks, histograms


def weight_cap_checks():
    count = 0
    for v in range(6):
        for u in range(v + 1):
            for A, C, L, B in product(range(5), repeat=4):

                def f(x):
                    return max(0, max(0, v * x - A) - max(0, u * max(0, C + x - L) - B))

                previous = f(0)
                for x in range(1, 8):
                    current = f(x)
                    assert previous <= current
                    previous = current
                    count += 1
    return count


def factor_checks():
    sites = [-1, 0, 1, 2]
    ys = [Z - 1, Z, Z + 1, 2 * Z]
    seeds = [
        X,
        X + 1,
        Y - Z,
        (Y - Z) ** 2 - X**2 * (Z + 1),
        (X - 1) * (Y - Z - 1),
        (Y - Z) ** 3 - X**3 * (Z + 2),
    ]
    count = 0
    for F, H in product(seeds, repeat=2):
        Q = s.expand(F * H)
        orders_q = [order(Q, x, y) for x, y in zip(sites, ys)]
        orders_f = [order(F, x, y) for x, y in zip(sites, ys)]
        for d in range(len(sites) + 1):
            for padding in [0, 2]:
                V, W, R = degree_y(Q) + padding, weight(Q, d) + padding, sum(orders_q)
                budget = max(0, (len(sites) - d) * V + W - R)
                lower = max(0, (len(sites) - d) * degree_y(F) + weight(F, d) - budget)
                assert lower <= sum(orders_f)
                # A second calculation uses exact multiplicativity of loss.
                assert loss(Q, d, sites, ys) == loss(F, d, sites, ys) + loss(H, d, sites, ys)
                b = degree_y(F)
                if b >= 2:
                    for a in range(b):
                        E = max(0, 2 * a * lower - len(sites) * (a * (a + 1) + 1))
                        assert E <= sum(discounted(b, r) for r in orders_f)
                count += 1
    # A coordinate-content factor genuinely violates r <= degY.
    F = X**3 * (Y - Z) ** 2
    assert degree_y(F) == 2 and order(F, 0, Z) == 5
    assert disc_order(2, 5) == 8 < 5 * 4
    return count


def chart_checks():
    """Diagnostic support for the remaining chart bridge; not a Lean result."""
    cases = 0
    for b, d, center in product([2, 3], [1, 2], [2, 3]):
        F = (Y - Z) ** b - X**b * (Z + 1)
        W = weight(F, d)
        transformed = s.Poly(
            s.cancel(X**W * F.subs({X: center + 1 / X, Y: Y / X**d}, simultaneous=True)),
            X,
            Y,
            domain=s.QQ.frac_field(Z),
        ).as_expr()
        for site in [0, 1]:
            new_site = s.Rational(1, site - center)
            received = Z
            assert order(F, site, received) == order(transformed, new_site, new_site**d * received)
            cases += 1
    return cases


def production_diagnostic():
    # Full-primary-factor case at the recovered p=3 binding table row.
    # This does not certify every factor allocation or any additional MCA count.
    n, d, b, W, m, R, a = 2**30, 2**28 - 1, 36, 10067157714, 948, 19843967009, 18
    A = (2 * b - 2) * W - b * (b - 1) * d
    G = (2 * b - 2) * m - b * (b - 1)
    E = 2 * a * R - n * (a * (a + 1) + 1)
    old = 2 * A * G + 2 * W * m
    new = 2 * max(0, A - E) * G + 2 * W * m
    assert (A, G, E) == (366472366680, 65100, 346089366692)
    assert (old, new) == (47733789472761744, 2672953929463344)
    assert 17 * new < old < 18 * new
    print(f"full-primary diagnostic only: old={old}, discounted={new}")


if __name__ == "__main__":
    bounds, histograms = integer_checks()
    monotone = weight_cap_checks()
    factors = factor_checks()
    charts = chart_checks()
    print(f"{bounds} integer supporting lines; {histograms} exhaustive histograms")
    print(f"{monotone} capped-weight monotonicity controls")
    print(f"{factors} exact factor budgets; {charts} chart-order controls")
    production_diagnostic()
