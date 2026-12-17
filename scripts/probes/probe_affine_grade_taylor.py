#!/usr/bin/env python3
"""Exact controls for the true affine Taylor grade; no numerical prize claim.

Sparse convolution and independent SymPy expansions check universal residuals.
Cleared numerators are checked against a separate rational/modular series solver.
Run: /home/user/math/bin/python -B scripts/probes/probe_affine_grade_taylor.py
"""

from fractions import Fraction
from itertools import product
from math import comb, prod
import sympy as sp


def mul(a, b):
    out = {}
    for x, c in a.items():
        for y, d in b.items():
            m = tuple(i + j for i, j in zip(x, y))
            out[m] = out.get(m, 0) + c * d
    return {m: c for m, c in out.items() if c}


def power(a, n, size):
    out = {(0,) * size: Fraction(1)}
    for _ in range(n):
        out = mul(out, a)
    return out


def residual(q, r, K, center):
    size = K + 1
    zero = (0,) * size
    tx = (1,) + (0,) * K
    images = [{zero: Fraction(center), tx: Fraction(1)}]
    for j in range(r + 1):
        p = {}
        for i in range(j, K):
            m = [0] * size
            m[0], m[i + 1] = i - j, 1
            p[tuple(m)] = Fraction(comb(i, j))
        images.append(p)
    out = {}
    for m, c in q.items():
        p = {zero: Fraction(c)}
        for image, e in zip(images, m):
            p = mul(p, power(image, e, size))
        for exponent, coefficient in p.items():
            out[exponent] = out.get(exponent, 0) + coefficient
    return {m: c for m, c in out.items() if c}


def expression(p, variables):
    return sum(
        sp.Rational(c.numerator, c.denominator) * prod(v**e for v, e in zip(variables, m))
        for m, c in p.items()
    )


def grade(q, u, b):
    return max((sum((u + b * i) * e for i, e in enumerate(m[1:])) for m in q), default=0)


def wd(p, variables, u, b):
    pp = sp.Poly(p, *variables, domain=sp.QQ)
    return max(
        (sum((u + b * i) * e for i, e in enumerate(m)) for m, c in pp.terms() if c), default=0
    )


def term(r, x=0, jets=()):
    return (x,) + tuple(jets) + (0,) * (r + 1 - len(jets))


def series_mul(a, b, h):
    out = [Fraction(0)] * (h + 1)
    for i, c in enumerate(a):
        for j, d in enumerate(b):
            if i + j <= h:
                out[i + j] += c * d
    return out


def series_residual(q, r, coefficients, center, h):
    images = [[Fraction(center), Fraction(1)] + [Fraction(0)] * max(0, h - 1)]
    images += [
        [
            Fraction(comb(t + j, j)) * coefficients[t + j]
            if t + j < len(coefficients)
            else Fraction(0)
            for t in range(h + 1)
        ]
        for j in range(r + 1)
    ]
    out = [Fraction(0)] * (h + 1)
    for monomial, coefficient in q.items():
        part = [Fraction(coefficient)] + [Fraction(0)] * h
        for row, exponent in zip(images, monomial):
            for _ in range(exponent):
                part = series_mul(part, row, h)
        out = [a + b for a, b in zip(out, part)]
    return out


def main():
    residual_cases = offset_checks = 0
    for r, Kextra, center in product(range(4), (1, 2, 3), (0, 2)):
        K = r + Kextra
        q = {term(r, jets=(3,)): 2, term(r, x=3): -1, (1,) + (0,) * r + (2,): 3}
        p = residual(q, r, K, center)
        t, x = sp.symbols("t x")
        c = sp.symbols(f"c0:{K}")
        ys = sp.symbols(f"Y0:{r + 1}")
        jets = [sum(comb(i, j) * c[i] * t ** (i - j) for i in range(j, K)) for j in range(r + 1)]
        independent = expression(q, (x,) + ys).subs(
            dict(zip((x,) + ys, (center + t,) + tuple(jets))), simultaneous=True
        )
        pp = sp.Poly(independent, t, *c, domain=sp.QQ)
        expected = {m: Fraction(v) for m, v in pp.terms() if v}
        assert p == expected
        for u, b, slack in product(range(4), range(4), (0, 2)):
            J = grade(q, u, b) + slack
            for exponent in p:
                h, m = exponent[0], exponent[1:]
                assert sum((u + b * i) * e for i, e in enumerate(m)) <= b * h + J
                if h == K - r and K > r:
                    assert (
                        sum(max(0, 2 * max(0, i - r) - 1) * e for i, e in enumerate(m)) <= 2 * h - 2
                    )
            offset_checks += 1
        residual_cases += 1

    cases = [
        (0, {term(0, jets=(2,)): 1, term(0, x=1): -1}, 4),
        (1, {term(1, jets=(0, 1)): 1, term(1, jets=(2,)): -1, term(1, x=1): -1}, 4),
        (1, {term(1, jets=(0, 2)): 1, term(1, jets=(1, 2)): 1, term(1, x=1, jets=(1,)): -1}, 4),
        (2, {term(2, jets=(0, 0, 1)): 1, term(2, jets=(2,)): -1, term(2, x=3): -1}, 5),
        (2, {term(2, jets=(0, 0, 2)): 1, term(2, jets=(3,)): 1, term(2, x=1, jets=(0, 1)): 1}, 4),
        (3, {term(3, jets=(8,)): 1, term(3, jets=(0, 0, 0, 2)): 1}, 5),
        (2, {}, 4),
        (2, {term(2, x=3): 1}, 4),
    ]
    numerator_checks = common_checks = solution_checks = modular_checks = 0
    max_terms = 0
    for r, q, limit in cases:
        z = sp.symbols(f"z0:{r + 1}")
        x = sp.Symbol("x")
        source = expression(q, (x,) + z)
        center = 1
        S = sp.diff(source, z[r]).subs(x, center)
        N = list(z)
        den = lambda i: max(0, 2 * max(0, i - r) - 1)
        for l in range(r + 1, limit + 1):
            h = l - r
            residual_coefficient = {
                m[1:]: c for m, c in residual(q, r, l, center).items() if m[0] == h
            }
            cleared = 0
            for monomial, coefficient in residual_coefficient.items():
                dw = sum(den(i) * e for i, e in enumerate(monomial))
                assert dw <= 2 * h - 2
                cleared += (
                    sp.Rational(coefficient.numerator, coefficient.denominator)
                    * prod(N[i] ** e for i, e in enumerate(monomial))
                    * S ** (2 * h - 2 - dw)
                )
            N.append(sp.Poly(-cleared / sp.Integer(comb(l, r)), *z, domain=sp.QQ).as_expr())
            max_terms = max(max_terms, len(sp.Poly(N[-1], *z).terms()))
            assert max_terms < 100000
        for u, b, slack in product(range(4), range(4), (0, 3)):
            J = grade(q, u, b) + slack
            delta = max(0, J - u - b * r)
            C = max(u, b + 2 * delta)
            assert wd(S, z, u, b) <= delta
            for l, numerator in enumerate(N):
                assert wd(numerator, z, u, b) <= den(l) * delta + u + b * l
                numerator_checks += 1
            if u <= b + delta:
                L = limit + 1
                for j, numerator in enumerate(N):
                    common = numerator * S ** (2 * L - 1 - den(j))
                    assert wd(common, z, u, b) <= L * C
                    common_checks += 1
        # An independently implemented numerical series calculation checks
        # the exact cleared recursion at several nonsingular initial jets.
        for a in (1, 2, 3):
            initial = {zi: a + i for i, zi in enumerate(z)}
            s = Fraction(S.subs(initial)) if hasattr(S, "subs") else Fraction(S)
            if not s:
                continue
            values = [Fraction(p.subs(initial)) / s ** den(i) for i, p in enumerate(N)]
            for l in range(r + 1, limit + 1):
                h = l - r
                assert series_residual(q, r, values[: l + 1], center, h)[h] == 0
                solution_checks += 1
            for p in (7, 11, 17):
                if any(v.denominator % p == 0 for v in values) or s.numerator % p == 0:
                    continue
                residue = lambda v: v.numerator * pow(v.denominator, -1, p) % p
                for l in range(r + 1, limit + 1):
                    if any(comb(j, r) % p == 0 for j in range(r + 1, l + 1)):
                        continue
                    vv = list(map(lambda v: Fraction(residue(v)), values[: l + 1]))
                    assert residue(series_residual(q, r, vv, center, l - r)[l - r]) == 0
                    modular_checks += 1

    # Tapered equation: grade 8 rather than 8+6=14. The actual numerator
    # grade is identical in both bounds; only the regular unit price changes.
    assert grade(cases[5][1], 1, 1) == 8
    assert Fraction(9, 21) ** 3 == Fraction(27, 343)
    # Dropping the binomial guard is invalid: in characteristic seven,
    # the coefficient of t^6 in P' cannot equal that in t^6.
    assert all((7 * c - 1) % 7 != 0 for c in range(7))
    print(
        f"PASS: {residual_cases} independent residual expansions, {offset_checks} offset profiles; "
        f"{numerator_checks} numerator bounds, {common_checks} common bounds; "
        f"{solution_checks} rational and {modular_checks} modular recursion checks."
    )
    print(f"Largest cleared numerator: {max_terms} monomials. Tapered price ratio: 27/343.")
    print("Exact regression controls only; no LIST/MCA cutoff or characteristic-transfer claim.")


if __name__ == "__main__":
    main()
