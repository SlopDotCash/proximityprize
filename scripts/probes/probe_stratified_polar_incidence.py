#!/usr/bin/env python3
"""Exact checks for the shared derivative-chart budget.

Symbolic identities test proper boundaries, repeated factors, the terminal
branch, and shifted weights. Production comparisons reuse the published fixed
interpolation profiles; their source/rank certificates are NOT recomputed here.
No numeric cutoff gain or extrapolation from a small field is asserted.
"""

from fractions import Fraction
from math import factorial, prod
import resource
import sympy as sp

from replay_pinned_list_floors import N, P_BLS, ROWS, price as reference_price


def require(condition, message):
    if not condition:
        raise AssertionError(message)


def chart_price(ratio, boundary, dimension):
    return sum(Fraction(boundary**i) * ratio ** (dimension - i) for i in range(dimension + 1))


def old_total(k, agreement, degree, cap, order):
    # Expand the successive degree envelopes independently of the recursive code.
    answer = Fraction(0)
    for d in range(order, 0, -1):
        answer += degree * Fraction(k * N * max(1, 2 * (degree - 1)), agreement) ** d
        degree = 2 * cap * degree
        cap = degree
    return answer + degree


def shared_total(k, agreement, v, w, u, b):
    j = u * v + b * w
    e = max(0, j - u - 3 * b)
    ratio = Fraction(k * N * max(u, b + 2 * e), agreement)
    multiplicity = prod(u + i * b for i in range(4))
    require(u > 0 and u <= b + e and multiplicity <= ratio, "weighted lift guards")
    regular = Fraction(j, multiplicity) * ratio**3
    boundary = Fraction(j, multiplicity) * (chart_price(ratio, e, 3) - ratio**3)
    # Use v, not v-cap: the supplied cap need not be the actual top degree.
    tail = old_total(k, agreement, v, v, 2)
    require(boundary * (2 * k - 1) <= regular, "uniform relative boundary bound")
    return regular + boundary + tail, regular, boundary, tail


def symbolic_checks():
    t, y, x, z = sp.symbols("t y x z")
    variables = (t, y, x, z)
    q = z**4 + x * z**2 + y * z + t
    derivatives = [sp.diff(q, z, i) for i in range(5)]
    polar = [t - 3 * z**4 - x * z**2, y + 4 * z**3 + 2 * x * z]
    curve = [t + 3 * z**4, y - 8 * z**3, x + 6 * z**2]
    point = list(variables)
    # Equality of ideals checked in both directions. The triangular RHS leaves
    # respectively (x,z), z, and no free variables.
    checks = 0
    for left, right in (
        (derivatives[:2], polar),
        (derivatives[:3], curve),
        (derivatives[:4], point),
    ):
        for generators, targets in ((left, right), (right, left)):
            basis = sp.groebner(generators, *variables, domain=sp.QQ)
            for target in targets:
                require(basis.reduce(target)[1] == 0, "quartic ideal identity")
                checks += 1
    require(derivatives[4] == 24, "quartic chart cover in characteristic >3")
    # Both boundary levels contain points. Omitting later strata loses these.
    require(
        derivatives[2].subs({t: -3, y: 8, x: -6, z: 1}) == 0 and derivatives[3].subs(z, 1) == 24,
        "curve stratum",
    )
    require(
        all(d.subs(dict.fromkeys(variables, 0)) == 0 for d in derivatives[:4]),
        "last stratum at the origin",
    )
    weighted_checks = 0
    for u, b in ((1, 0), (1, 1), (2, 1), (3, 2)):
        weights = [u + i * b for i in range(4)]
        substitution = {
            v: shift + v**weight for v, shift, weight in zip(variables, (2, 3, 5, 7), weights)
        }
        j = max(sum(a * w for a, w in zip(m, weights)) for m, _ in sp.Poly(q, *variables).terms())
        for i, d in enumerate(derivatives):
            pulled = sp.Poly(sp.expand(d.subs(substitution, simultaneous=True)), *variables)
            require(pulled.total_degree() <= j - i * weights[-1], "shifted derivative degree")
            weighted_checks += 1
    for c in range(2, 13):
        repeated = (z - t) ** c
        require(
            all(sp.diff(repeated, z, i).subs(z, t) == 0 for i in range(c)),
            "repeated hypersurface needs a later selector",
        )
        require(sp.diff(repeated, z, c) == factorial(c), "repeated chart cover")
        terminal = x * z**c + y
        require(sp.diff(terminal, z, c) == factorial(c) * x, "unexpanded terminal degree")
        require(
            all(sp.diff(terminal, z, i).subs({x: 0, y: 0}) == 0 for i in range(c + 1)),
            "terminal surface must be retained",
        )
    require(sp.Poly(sp.diff(z**5, z), z, modulus=5).is_zero, "small characteristic guard")
    print(
        "PASS symbolic:",
        checks,
        "two-way ideal reductions,",
        weighted_checks,
        "weighted pullbacks, 11 repeated and terminal families, characteristic control",
    )


def production_checks():
    budget = P_BLS // 2**128
    for row, b in zip(ROWS, (45, 43, 48, 54)):
        k, a, m, w, v, c = (row[key] for key in ("k", "A", "m", "W", "V", "c"))
        old = old_total(k, a, v, c, 3)
        require(old == reference_price(k, a, v, c, 3, True), "independent expanded old price")
        new, reg, boundary, tail = shared_total(k, a, v, w, 10, b)
        unweighted_regular = v * Fraction(k * N * max(1, 2 * (v - 1)), a) ** 3
        old_singular = old - unweighted_regular
        weighted_old = reg + old_singular
        require(reg < new < weighted_old < old <= budget, "strict same-weight price gain")
        require(old_singular > 1000 * (boundary + tail), "singular reduction over 1000 fold")
        require(new > 2 * N, "does not certify the named-prime budgets")
        require(row["source"] == m * a * row["Z"] - (k - 1) * row["T"], "source affine formula")
        require(
            row["source"] > N * row["rank"] >= row["source"] - m * row["Z"],
            "fixed interpolation predecessor fails",
        )
        # All lower A fail the fixed source test; the new price already fits at A.
        require(new <= budget, "same-profile budget passes")
        r0 = Fraction(k * N * max(1, 2 * (v - 1)), a)
        all_order_tail = v * (r0**2 + v * r0 + v * v - v + 1)
        require(
            all_order_tail == v * sum(chart_price(r0, v - 1, d) for d in range(3)),
            "expanded all-order lower price",
        )
        require(all_order_tail < tail, "all-order descent further lowers tail")
        require(reg + boundary + all_order_tail <= budget, "full new list-step price")
        print(
            "PASS rate 1/" + str(row["den"]),
            "weights=",
            (10, b),
            "boundary/regular <= 1/" + str(2 * k - 1),
            "singular reduction floor=",
            old_singular // (boundary + tail),
            "same-weight total savings ppm floor=",
            (weighted_old - new) * 10**6 // weighted_old,
            "fixed-profile cutoff gain=0",
        )
        # Rational arithmetic independently checks the finite geometric sum.
        e = 10 * v + b * w - 10 - 3 * b
        r = Fraction(k * N * (b + 2 * e), a)
        require((r - e) * chart_price(r, e, 3) == r**4 - e**4, "telescoping identity")
    print(
        "PASS scope: BLS budget",
        budget,
        "; named budgets",
        N,
        2 * N,
        "; no LIST or MCA endpoint claimed",
    )


def main():
    import argparse

    argparse.ArgumentParser(description=__doc__).parse_args()
    resource.setrlimit(resource.RLIMIT_AS, (8 * 1024**3, 8 * 1024**3))
    symbolic_checks()
    production_checks()
    print("PASS peak resident KiB:", resource.getrusage(resource.RUSAGE_SELF).ru_maxrss)


if __name__ == "__main__":
    main()
