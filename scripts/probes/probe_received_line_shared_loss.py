#!/usr/bin/env python3
"""Exact polynomial and arithmetic controls for the shared positive-loss proof.

These are tests of an algebraic theorem, not finite-field evidence for a cutoff.
Both symbolic expansion and independent Hasse coefficients compute local orders.
"""

from itertools import product
import sympy as sp
from probe_received_line_cofactor import (
    X,
    Z,
    Y,
    P2,
    poly,
    weight,
    plane_degree,
    restrict,
    order_expansion,
    order_coefficients,
)


def data(f, p, d, e, grid, uv):
    orders = []
    for x, (u, v) in zip(grid, uv):
        a = order_expansion(f, x, u, v, p)
        assert a == order_coefficients(f, x, u, v, p)
        orders.append(a)
    return weight(f, d) + e * f.degree(Y) - sum(orders)


def polynomial_controls():
    cases = orders = divisors = negative = 0
    for p in (17, 101, P2):
        grid = list(range(6))
        d = 1
        e = 3
        f = poly(Y - X - Z, p)
        g = poly(Y - (2 * X + 1) - Z * (X + 1), p)
        uv = [(x, 1) if x < 3 else (2 * x + 1, x + 1) for x in grid]
        fs = (f, g)
        losses = [data(h, p, d, e, grid, uv) for h in fs]
        assert losses == [1, 1]
        orders += len(fs) * len(grid)
        # Use enough distinct scalar labels to exceed the resultant cutoff.
        G = list(range(15))
        for h, q in ((f, X + Z), (g, 2 * X + 1 + Z * (X + 1))):
            for z in G:
                qz = sp.expand(q.subs(Z, z))
                assert restrict(h, z, qz, p).is_zero
                errors = sum(
                    (int(qz.subs(X, x)) - u - z * v) % p != 0 for x, (u, v) in zip(grid, uv)
                )
                assert errors <= e
        for a, b, c in product((1, 2, 3), (1, 2), (0, 1)):
            content = poly((X * (X - 1)) ** c * (Z - 3) ** c, p)
            Q = poly(f.as_expr() ** a * g.as_expr() ** b * content.as_expr(), p)
            assert plane_degree(Q) + Q.degree(Y) < len(G)
            dq = data(Q, p, d, e, grid, uv)
            dc = data(content, p, d, e, grid, uv)
            assert dq == a * losses[0] + b * losses[1] + dc
            assert sum(max(0, z) for z in losses) <= max(0, dq)
            # The theorem controls every divisor, not just the selected set.
            for i, j, k in ((0, 0, 0), (a, 0, c), (0, b, c), (a, b, c)):
                H = poly(f.as_expr() ** i * g.as_expr() ** j * (X * (X - 1) * (Z - 3)) ** k, p)
                assert data(H, p, d, e, grid, uv) >= 0
                divisors += 1
                orders += len(grid)
            cases += 1
            orders += 2 * len(grid)
        # A negative parent is permitted when there is just one active family.
        uv1 = [(x, 1) for x in grid]
        for a in (1, 2, 3):
            Q = poly(f.as_expr() ** a, p)
            df = data(f, p, d, 0, grid, uv1)
            dq = data(Q, p, d, 0, grid, uv1)
            assert dq == a * df < 0 and max(0, df) == max(0, dq) == 0
            negative += 1
            orders += 2 * len(grid)
        # Removing the large-family guard is false: the second family has only
        # z=0,1, exactly where Z^2=Z, while the parent still has negative loss.
        h = poly(Y - X - Z**2, p)
        Q = poly(f.as_expr() * h.as_expr(), p)
        for z in (0, 1):
            assert restrict(h, z, X + z, p).is_zero
        df, dh, dq = [data(j, p, d, 0, grid, uv1) for j in (f, h, Q)]
        assert (df, dh, dq) == (-5, 1, -4)
        assert max(0, df) + max(0, dh) > max(0, dq)
        assert 2 <= h.degree(Y) * plane_degree(Q) + Q.degree(Y) * plane_degree(h)
        orders += 3 * len(grid)
    print(
        f"polynomial families={cases}, divisor controls={divisors}, independently checked orders={orders}, negative-parent controls={negative}, missing-guard counterexamples=3"
    )


def height_controls():
    count = 0
    for A, u, R, C, delta in product(range(8), range(6), range(8), range(6), range(8)):
        lhs = max(0, A - max(0, u * max(0, R - delta) - C))
        rhs = max(0, A + C - u * R) + u * delta
        assert lhs <= rhs
        count += 1
    # Shared positive losses may be weighted once by the largest height coefficient.
    allocations = 0
    for ds in product(range(-3, 4), repeat=3):
        budget = sum(max(0, x) for x in ds)
        for cs in product(range(4), repeat=3):
            assert sum(c * max(0, x) for c, x in zip(cs, ds)) <= max(cs) * budget
            allocations += 1
    print(f"truncated-height inequalities={count}, shared weighted-loss allocations={allocations}")


if __name__ == "__main__":
    polynomial_controls()
    height_controls()
    print("PASS: exact shared-loss controls; universal statements are proved in Lean")
