#!/usr/bin/env python3
"""Exact finite-field controls for the universal Lean witness-order theorem.
These controls do not prove a production P2 cutoff.
"""

from itertools import product
from random import Random
import sympy as s

X, Y = s.symbols("X Y")
rng = Random(1309)


def poly(f, p):
    return s.Poly(f, X, Y, modulus=p)


def order(f, x, y, p):
    g = poly(f.as_expr().subs({X: X + x, Y: Y + y}, simultaneous=True).expand(), p)
    assert not g.is_zero
    return min(i + j for (i, j), c in g.terms() if c)


def degree_x(f):
    return max(i for (i, j), c in f.terms() if c)


def weight(f, d):
    return max(i + d * j for (i, j), c in f.terms() if c)


def check():
    count = 0
    repeated = 0
    content = 0
    specialized = 0
    for p in (2, 3, 5, 7):
        for k in range(65):
            a = sum(rng.randrange(p) * X**i * Y**j for i, j in product(range(3), repeat=2))
            h = 1 + X + Y
            f = poly(a * h ** (k % 3) * X ** (k % 2), p)
            if f.is_zero:
                continue
            q = sum(rng.randrange(p) * X**i for i in range(3))
            fq = s.Poly(f.as_expr().subs(Y, q), X, modulus=p)
            if fq.is_zero:
                continue
            d = max(0, s.Poly(q, X, modulus=p).degree())
            b = f.degree(Y)
            ys = [rng.randrange(p) for _ in range(p)]
            err = sum((q.subs(X, x) - ys[x]) % p != 0 for x in range(p))
            orders = [order(f, x, ys[x], p) for x in range(p)]
            for x in range(p):
                shifted = s.Poly(fq.as_expr().subs(X, X + x).expand(), X, modulus=p)
                mult = min(m[0] for m, c in shifted.terms() if c)
                assert orders[x] <= mult + (0 if (q.subs(X, x) - ys[x]) % p == 0 else b)
            assert sum(orders) <= fq.degree() + err * b <= weight(f, d) + err * b
            repeated += k % 3 == 2
            content += k % 2
            count += 1
            # Add an independent scalar coefficient whose specialization vanishes.
            Z = s.symbols("Z")
            z = k % p
            F = f.as_expr() + (Z - z) * (1 + X + Y) ** 3
            for x in range(p):
                g = s.Poly(
                    F.subs({X: X + x, Y: Y + ys[x]}, simultaneous=True).expand(), X, Y, Z, modulus=p
                )
                before = min(i + j for (i, j, k0), c in g.terms() if c)
                assert before <= orders[x]
                specialized += 1
    # Off-site degree charge is sharp; omitting it is false.
    for b in range(1, 10):
        f = poly(Y**b, 101)
        assert order(f, 0, 0, 101) == b
        assert s.Poly(f.as_expr().subs(Y, 1), X).degree() == 0
    # The nonzero-restriction guard is essential, even with repeated factors.
    for b in range(1, 10):
        f = poly((Y - X) ** b, 101)
        assert s.Poly(f.as_expr().subs(Y, X), X, modulus=101).is_zero and order(f, 0, 0, 101) == b
    arithmetic = 0
    for a in range(1, 6):
        for b, c, wF, wH, e in product(range(4), repeat=5):
            W = a * wF + wH
            l = a * b + c
            for rF in range(5):
                rH = wH + e * c
                R = min(a * rF + rH, W + e * l)
                assert max(0, wF + e * b - max(0, W + e * l - R)) <= rF
                arithmetic += 1
    print(
        f"PASS: {count} nonzero restrictions; {repeated} repeated-factor and {content} coordinate-content cases; {specialized} scalar-specialization orders; {arithmetic} exact repeated-factor budgets; 18 sharpness/guard cases"
    )


if __name__ == "__main__":
    check()
