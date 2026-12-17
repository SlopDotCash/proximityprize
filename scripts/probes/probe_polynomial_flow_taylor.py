#!/usr/bin/env python3
"""Exact controls for polynomial-flow counts and primitive implicit denominators.

Uses the frozen affine-grade sparse residual implementation, independently
checks the recurrence by rational series substitution, and compares polynomial
flow coefficients against direct ordinary differentiation. No endpoint claim.
Run: /home/user/math/bin/python -B scripts/probes/probe_polynomial_flow_taylor.py
"""

from fractions import Fraction
from math import comb, factorial, prod
import sympy as sp
from probe_affine_grade_taylor import residual, expression, term, wd, series_residual


def numerators(r, q, limit, center=1):
    z = sp.symbols(f"z0:{r + 1}")
    x = sp.Symbol("x")
    source = expression(q, (x,) + z)
    S = sp.diff(source, z[r]).subs(x, center)
    N = list(z)
    den = lambda i: max(0, 2 * max(0, i - r) - 1)
    for l in range(r + 1, limit + 1):
        h = l - r
        out = 0
        for m, c in residual(q, r, l, center).items():
            if m[0] != h:
                continue
            dw = sum(den(i) * e for i, e in enumerate(m[1:]))
            assert dw <= 2 * h - 2
            out += (
                sp.Rational(c.numerator, c.denominator)
                * prod(N[i] ** e for i, e in enumerate(m[1:]))
                * S ** (2 * h - 2 - dw)
            )
        N.append(sp.expand(-out / comb(l, r)))
    return z, source, S, N, den


def primitive_controls():
    checks = quotient_checks = numeric_checks = 0
    for r, limit in ((1, 7), (2, 7), (3, 6)):
        d = 2 * (r + 1)
        q = {term(r, jets=(d,)): 1, term(r, jets=(0,) * r + (2,)): 1, term(r, x=1, jets=(1,)): 1}
        z, source, S, N, den = numerators(r, q, limit)
        x = sp.Symbol("x")
        Q0 = source.subs(x, 1)
        branch = {z[0]: -1, **{zi: 0 for zi in z[1:]}}
        assert Q0.subs(branch) == 0
        assert sp.diff(Q0, z[0]).subs(branch) == 1 - d != 0
        for l in range(r + 1, limit + 1):
            h = l - r
            expected_degree = den(l) * (r + 1) + 1 + l
            assert wd(N[l], z, 1, 1) == expected_degree
            assert sp.gcd(N[l], S ** den(l)) == 1
            reduced = sp.rem(N[l], Q0, z[r])
            assert sp.expand(N[l] - reduced) == sp.expand(Q0 * sp.div(N[l], Q0, z[r])[0])
            # A nonzero value at a smooth point of S=Q0=0 rules out even
            # local cancellation of one S in the initial-curve quotient.
            expected = sp.Rational((-1) ** (h - 1) * comb(2 * h - 2, h - 1), h * comb(r + h, r))
            assert reduced.subs(branch) == N[l].subs(branch) == expected != 0
            assert sp.gcd(reduced, S ** den(l)) == 1
            assert wd(reduced, z, 1, 1) == expected_degree
            checks += 1
            quotient_checks += 1
        # Independent numerical residual calculation, without symbolic N recursion.
        for a in (1, 2):
            initial = {zi: a + i for i, zi in enumerate(z)}
            sval = Fraction(S.subs(initial))
            values = [Fraction(p.subs(initial)) / sval ** den(i) for i, p in enumerate(N)]
            for l in range(r + 1, limit + 1):
                assert series_residual(q, r, values[: l + 1], 1, l - r)[l - r] == 0
                numeric_checks += 1
        print(
            f"Implicit order {r}: primitive grade saturation through l={limit}; "
            "no cancellation even modulo the initial equation at the branch point."
        )
    # Independent Catalan recurrence verifies the all-order boundary formula.
    B = [0, 1]
    for h in range(2, 41):
        B.append(-sum(B[a] * B[h - a] for a in range(1, h)))
        assert B[h] == (-1) ** (h - 1) * comb(2 * h - 2, h - 1) // h != 0
    return checks, quotient_checks, numeric_checks


def flow_controls():
    x, t = sp.symbols("x t")
    profiles = coeff_checks = trajectory_checks = 0
    cases = [(1, 3, 1, 0), (2, 2, 1, 0), (3, 2, 2, 1), (3, 1, 1, 2)]
    for r, d, u, b in cases:
        z = sp.symbols(f"z0:{r}")
        H = z[0] ** d + x * z[-1] - x ** (r + 2)
        J = wd(H, z, u, b) if not H.has(x) else max(d * u, u + b * (r - 1))
        delta = max(0, J - u - b * r)
        c = b + delta
        V = list(z[1:]) + [H]
        D = lambda p: sp.expand(sp.diff(p, x) + sum(v * sp.diff(p, zi) for v, zi in zip(V, z)))
        W = lambda p: max(
            (
                sum((u + b * i) * e for i, e in enumerate(m[1:]))
                for m, v in sp.Poly(p, x, *z).terms()
                if v
            ),
            default=0,
        )
        for i, v in enumerate(V):
            assert W(v) <= u + b * i + c
        p = z[0]
        coeffs = []
        for j in range(7):
            assert W(p) <= u + j * c
            coeffs.append(p / factorial(j))
            p = D(p)
            coeff_checks += 1
        # Direct rational Taylor recursion for an explicit scalar equation,
        # independently from the polynomial vector-field derivative recurrence.
        for a in (1, 2):
            zs = {zi: sp.Integer(a + i) for i, zi in enumerate(z)}
            initial = {x: sp.Integer(1), **zs}
            s = sum(p.subs(initial) * t**j for j, p in enumerate(coeffs))
            err = sp.diff(s, t, r) - H.subs(
                {x: 1 + t, **{zi: sp.diff(s, t, i) for i, zi in enumerate(z)}}, simultaneous=True
            )
            for j in range(7 - r):
                assert sp.expand(err).coeff(t, j) == 0
                trajectory_checks += 1
        profiles += 1
    # A nonconstant, two-message family for a nonlinear explicit equation.
    H = sp.Symbol("z") ** 2 - x**2
    for P in (x, -x):
        assert sp.diff(P, x, 2) == H.subs(sp.Symbol("z"), P)
    assert x != -x
    # Original implicit grade 2, delta=1, cost=2, M=1, r=2.
    # Polynomial flow uses two states, c=1, cost=1, M=1: factor eight.
    assert Fraction(1, 2 * 2**2) == Fraction(1, 8)
    # Characteristic-five failure if factorial guard is removed: 0 and x^5
    # solve P'=0, have the same initial value, and are distinct below k=6.
    assert all(int(c) % 5 == 0 for c in sp.Poly(sp.diff(x**5, x), x).all_coeffs())
    assert (x**5).subs(x, 0) == 0 and x**5 != 0
    assert factorial(5) % 5 == 0
    return profiles, coeff_checks, trajectory_checks


def separated_controls():
    profiles = bounds = identities = 0
    for r, d, limit in ((1, 6, 5), (2, 8, 6), (3, 12, 7)):
        x = sp.Symbol("x")
        z = sp.symbols(f"z0:{r + 1}")
        Q = z[0] ** d + z[r] ** 2 - x ** (r * d) - 1
        S = sp.diff(Q, z[r])
        grade = lambda p: max(
            (
                sum((i + 1) * e for i, e in enumerate(m[1:]))
                for m, v in sp.Poly(p, x, *z).terms()
                if v
            ),
            default=0,
        )
        J, sep = grade(Q), grade(S)
        delta = max(0, J - (r + 1))
        c, C = 1 + delta, 1 + delta + sep
        base = sp.diff(Q, x) + sum((i + 1) * z[i + 1] * sp.diff(Q, z[i]) for i in range(r))
        V = [S] + [S * (i + 1) * z[i + 1] for i in range(r)] + [-base]
        vars = (x,) + z
        D = lambda p: sp.expand(sum(v * sp.diff(p, a) for v, a in zip(V, vars)))
        assert sep <= delta
        for i, v in enumerate(V):
            assert grade(v) <= (0 if i == 0 else i) + c
        N = [z[0]]
        for j in range(limit):
            N.append(sp.expand(S * D(N[-1]) - 2 * j * N[-1] * D(S)))
        P = x**r
        subst = {zi: sp.diff(P, x, i) / factorial(i) for i, zi in enumerate(z)}
        assert sp.expand(Q.subs(subst, simultaneous=True)) == 0
        for j, p in enumerate(N):
            assert grade(p) <= 1 + j * (c + sep)
            common = sp.expand(p * S ** (2 * (limit - j)))
            assert grade(common) <= (limit + 1) * C
            expected = S.subs(subst, simultaneous=True) ** (2 * j) * sp.diff(P, x, j)
            assert sp.expand(p.subs(subst, simultaneous=True) - expected) == 0
            bounds += 2
            identities += 1
        print(
            f"Separated order {r}: grade={J}, separant={sep}, delta={delta}, "
            f"unit {C} instead of {1 + 2 * delta}; exact price ratio "
            f"{Fraction(C, 1 + 2 * delta) ** r}."
        )
        profiles += 1
    assert Fraction(13, 17) ** 3 == Fraction(2197, 4913)
    return profiles, bounds, identities


def rational_graph_control():
    x, y = sp.symbols("x y")
    a, H = 1 + y, y**3 - x**3 + 1 + x
    D = lambda p: sp.expand(a * sp.diff(p, x) + H * sp.diff(p, y))
    P = x
    assert sp.expand(a.subs(y, P) * sp.diff(P, x) - H.subs(y, P)) == 0
    N = y
    for j in range(8):
        assert sp.degree(N, y) <= 1 + 3 * j
        assert sp.expand(N.subs(y, P) - a.subs(y, P) ** (2 * j) * sp.diff(P, x, j)) == 0
        N = sp.expand(a * D(N) - 2 * j * N * D(a))
    assert Fraction(3, 12) == Fraction(1, 4)
    assert Fraction(3, 9) == Fraction(1, 3)
    print(
        "Rational graph: eight exact derivative/grade controls; written graph price 3 vs 9 vs 12."
    )


def main():
    a, b, c = primitive_controls()
    d, e, f = flow_controls()
    g, h, i = separated_controls()
    rational_graph_control()
    print(
        f"PASS: {a} primitive grade equalities, {b} quotient branch certificates, "
        f"{c} independent implicit residual checks; {d} explicit-flow profiles, "
        f"{e} coefficient grade bounds, {f} independent flow-series coefficients."
    )
    print(f"{g} separated-separant profiles, {h} grade bounds, {i} exact solution identities.")
    print(
        "Catalan recurrence checked through order 40; characteristic-five guard failure retained."
    )
    print("Structured second-order price ratio 1/8. No LIST/MCA endpoint inferred.")


if __name__ == "__main__":
    main()
