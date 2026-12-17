#!/usr/bin/env python3
"""Exact controls for full cofactor extraction, selection and contact pricing.

Small fields and the literal P2 modulus test a field-uniform Lean theorem;
none of these finite examples determines a production MCA threshold.
"""

from itertools import product
from math import comb
import sympy as sp

X, Z, Y, U, V = sp.symbols("X Z Y U V")
P2 = 2**30 * (2**129 + 13) + 1


def poly(f, p):
    return sp.Poly(f, X, Z, Y, modulus=p)


def weight(f, d):
    return max((i + d * k for (i, j, k), _ in f.terms()), default=0)


def plane_degree(f):
    return max((j + k for (i, j, k), _ in f.terms()), default=0)


def restrict(f, z, q, p):
    return sp.Poly(f.as_expr().subs({Z: z, Y: q}, simultaneous=True), X, modulus=p)


def order_expansion(f, x, u, v, p):
    g = sp.Poly(
        f.as_expr().subs({X: x + U, Y: u + Z * v + V}, simultaneous=True), U, V, Z, modulus=p
    )
    assert not g.is_zero
    return min(i + j for (i, j, k), _ in g.terms())


def order_coefficients(f, x, u, v, p):
    # Independent Hasse coefficient calculation; no symbolic translation.
    out = {}
    for (i, j, k), c in f.terms():
        for a in range(i + 1):
            for b in range(k + 1):
                for h in range(k - b + 1):
                    key = a, b, j + h
                    val = int(c) * comb(i, a) * pow(x, i - a, p)
                    val *= comb(k, b) * comb(k - b, h) * pow(u, k - b - h, p) * pow(v, h, p)
                    out[key] = (out.get(key, 0) + val) % p
    return min(a + b for (a, b, j), c in out.items() if c)


def selection_controls():
    checked = large = 0
    for p in (3, 5, 7, 101, P2):
        for b in (1, 2, 3):
            # Linear in Z with unit Z coefficient: irreducible over every field.
            f = poly((Y - X) ** b - Z, p)
            G = {}
            for r in range(min(p, 45)):
                G.setdefault(pow(r, b, p), X + r)
            for repeated, content in product((1, 2), (0, 1, 2)):
                H = poly((Y - X - 1) ** repeated * (Z - 2) ** content * (X + 1) ** 2, p)
                res = sp.Poly(sp.resultant(f.as_expr(), H.as_expr(), Y), X, Z, modulus=p)
                assert not res.is_zero  # F does not divide H, independently checked.
                cap = b * plane_degree(H) + H.degree(Y) * plane_degree(f) - b * H.degree(Y)
                assert res.degree(Z) <= cap
                common = [z for z, q in G.items() if restrict(H, z, q, p).is_zero]
                assert len(common) <= res.degree(Z) <= cap
                for z, q in G.items():
                    assert restrict(f, z, q, p).is_zero
                    if z in common:
                        assert sp.Poly(res.as_expr().subs(Z, z), X, modulus=p).is_zero
                if len(G) > cap:
                    assert any(not restrict(H, z, q, p).is_zero for z, q in G.items())
                    large += 1
                # Removing just one of two copies leaves every selected section.
                Q = f**2 * H
                once = Q.exquo(f)
                assert all(restrict(once, z, q, p).is_zero for z, q in G.items())
                assert Q.exquo(f**2) == H
                checked += 1
    # The strict resultant threshold cannot be weakened to equality.
    for p in (7, 101, P2):
        G = range(3)
        f = poly(Y - Z, p)
        H = poly(sp.prod(Z - z for z in G), p)
        assert len(G) == plane_degree(H)
        assert all(restrict(f, z, z, p).is_zero and restrict(H, z, z, p).is_zero for z in G)
    print(
        f"selection: {checked} exact resultants, {large} large-label witnesses, 3 strict-cutoff counterexamples"
    )


def contact_controls():
    cases = orders = strict = 0
    for p in (2, 3, 5, 101, P2):
        for n in (1, 3):
            if n > p:
                continue
            sites = list(range(n))
            A = sp.prod(X - x for x in sites)
            labels = list(range(min(5, p)))
            C = sp.prod(Z - z for z in labels)
            # Odd X degree makes Z^2+A*C a nonsquare in F_p(Z)(X),
            # including characteristic two. Hence this quadratic is irreducible.
            f = poly(Y**2 - Z**2 - A * C, p)
            assert f.degree(X) % 2 == 1
            for a, h, wrong in product((1, 2, 3), (0, 1, 2), (False, True)):
                H = poly((X - sites[0]) ** 2 * ((Y - Z) * X + 1) ** h * (Z - 1) ** 2, p)
                Q = f**a * H
                z = 0  # The scalar content is nonzero at this label.
                q = sp.Integer(0)
                assert restrict(f, z, q, p).is_zero
                assert not restrict(H, z, q, p).is_zero
                # Exact maximal-power extraction, independent of construction.
                rest, multiplicity = Q, 0
                while True:
                    quotient, remainder = rest.div(f)
                    if not remainder.is_zero:
                        break
                    rest, multiplicity = quotient, multiplicity + 1
                assert multiplicity == a and rest == H
                u = [int(wrong and x == sites[-1]) for x in sites]
                v = [1] * n
                e = sum(ui != z for ui in u)
                sums = []
                for P in (f, H, Q):
                    local = [order_expansion(P, x, ui, vi, p) for x, ui, vi in zip(sites, u, v)]
                    assert local == [
                        order_coefficients(P, x, ui, vi, p) for x, ui, vi in zip(sites, u, v)
                    ]
                    sums.append(sum(local))
                    orders += n
                If, Ih, Iq = sums
                assert Iq == a * If + Ih
                assert weight(Q, 0) == a * weight(f, 0) + weight(H, 0)
                assert Q.degree(Y) == a * f.degree(Y) + H.degree(Y)
                assert Ih <= weight(H, 0) + e * H.degree(Y)
                for R in {0, max(0, Iq - 1), Iq}:
                    delta = max(0, weight(Q, 0) + e * Q.degree(Y) - R)
                    bound = max(0, weight(f, 0) + e * f.degree(Y) - delta // a)
                    assert bound <= If
                    strict += bound > max(0, weight(f, 0) + e * f.degree(Y) - delta)
                cases += 1
    assert strict > 0
    print(
        f"contacts: {cases} maximal extractions, {orders} independently computed orders, {strict} strict multiplicity savings"
    )


def budget_controls():
    cases = negative = 0
    for a, rf, wf, wh, b, c, e in product(
        range(1, 5), range(6), range(4), range(3), range(1, 4), range(3), range(3)
    ):
        W, l = a * wf + wh, a * b + c
        rh = wh + e * c
        for R in {0, a * rf + rh, max(0, a * rf + rh - 1)}:
            delta = max(0, W + e * l - R)
            assert max(0, wf + e * b - delta // a) <= rf
            negative += W + e * l < R
            cases += 1
    assert negative > 0
    # Regression: a negative defect cannot be inserted without truncation.
    assert max(0, 10 + 2 * 2 - max(0, 10 + 2 * 2 - 20)) == 14
    assert 20 > 14
    print(f"budgets: {cases} exact inequalities, {negative} negative untruncated defects")


if __name__ == "__main__":
    selection_controls()
    contact_controls()
    budget_controls()
    print(
        "PASS: full-cofactor selection and multiplicity-preserving contacts; no cutoff inferred from finite examples"
    )
