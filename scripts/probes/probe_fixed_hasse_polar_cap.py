#!/usr/bin/env python3
# SPDX-License-Identifier: MIT OR Apache-2.0
"""Exact controls for the fixed-Hasse polar assembly (not proof certificates).

The universal theorems are in FixedHasseTranslation/Basis/PolarCap. This checks
mixed rational/polynomial matrices, sharp multiple-site charging, integer discard,
and the named-P2 quarter peak without assuming its geometric height is proved.
Run with /home/user/math/bin/python. No floating point, randomness, or network.
"""
from itertools import product
from math import comb

import sympy as sy

from probe_fixed_hasse_rows import entry, indices, rank_mod, rank_rational, matrix, P2


def mixed(s, h, a, b, order, exponent):
    return h**(s - sum(exponent)) * entry((a, b), order, exponent)


def translation(u, v, exponent, local_exponent):
    return entry((u, v), local_exponent, exponent)


def mixed_matrix_controls():
    x = sy.Symbol("x")
    p = x * (x - 1)
    s, d, a = 2, 2, 2
    cols = indices(s)
    total_order = 2
    shortfall = sum(max(a - sum(w), 0) for w in cols)
    weight = sum(map(sum, cols))
    assert (len(cols), shortfall, weight) == (6, 4, 8)
    for rational in (False, True):
        data = [(sy.Integer(1), x, x*x, o) for o in ((0, 0), (1, 0), (0, 1))]
        for j, (u, v) in enumerate(((1, 0), (0, 1), (1, 1))):
            h = x+j+2 if rational else sy.Integer(1)
            data.append((h, h*x+u*p, h*x*x+v*p, (0, 0)))
        mat = sy.Matrix([[mixed(s, h, u, v, o, w) for w in cols]
                         for h, u, v, o in data])
        det = sy.Poly(mat.det(method="domain-ge"), x)
        assert det != 0 and det.degree() == 12
        assert sy.expand(det.as_expr() - p**6) == 0
        local_order = a*len(data) - shortfall - total_order
        assert local_order == 6
        for site in (0, 1):
            u, v = site, site*site
            local = sy.Matrix([[mixed(s, h, aa-u*h, bb-v*h, o, w) for w in cols]
                               for h, aa, bb, o in data])
            change = sy.Matrix([[translation(u, v, w, j) for w in cols] for j in cols])
            assert all(sy.expand(z) == 0 for z in mat-local*change)
            assert change.det() == 1
            assert det.rem(sy.Poly((x-site)**local_order, x)).is_zero
            assert not det.rem(sy.Poly((x-site)**(local_order+1), x)).is_zero
        heights = [0, 0, 0] + [int(rational)]*3
        global_bound = s*sum(heights) + d*weight - d*total_order
        assert det.degree() <= global_bound
        lhs = a*2*len(data)+d*total_order
        rhs = 2*shortfall + 2*total_order + s*sum(heights)+d*weight
        assert lhs <= rhs
        if not rational:
            assert det.degree() == global_bound and lhs == rhs
        # In characteristic two the polynomial and its degree survive, though
        # there are just two base-field sites; no large-characteristic inference.
        for prime in (2, 5, P2):
            reduced = sy.Poly(det.as_expr(), x, modulus=prime)
            assert reduced.degree() == 12
            assert reduced.rem(sy.Poly(p**6, x, modulus=prime)).is_zero
    print("PASS: mixed 6x6 determinants, polynomial and rational rows; two-site order 6+6.")
    print("Sharp control: polynomial case attains global degree and aggregated incidence equality.")


def translation_controls():
    # Compare coefficient extraction in two formal variables with the binomial
    # entry and common column transformation; include orders beyond the columns.
    u, v = sy.symbols("u v")
    count = 0
    for s in range(4):
        cols = indices(s)
        for w in cols:
            for o in indices(s+1):
                direct = mixed(s, 2, 3, -1, o, w)
                coeff = sy.Poly(2**(s-sum(w))*(3+u)**w[0]*(-1+v)**w[1], u, v)
                assert direct == coeff.coeff_monomial(u**o[0]*v**o[1])
                shifted = sum(mixed(s, 2, 3-5*2, -1-(-3)*2, o, j)
                              * translation(5, -3, w, j) for j in cols)
                assert direct == shifted
                count += 1
    print(f"PASS: {count} exact coefficient and shared-translation controls.")


def integer_discard_controls():
    count = 0
    for k in range(1, 6):
        for gap in range(1, 13):
            minimum = (gap-1)//k + 1
            assert minimum*k >= gap and (minimum-1)*k < gap
            for costs in product(range(5), repeat=4):
                budget = sum(costs)
                expensive = sum(gap <= k*c for c in costs)
                assert expensive <= budget//minimum <= k*budget//gap
                count += 1
    # Strict improvement, attained: four rows of cost 2 have budget 8.
    assert (8//((4-1)//3+1), 3*8//4) == (4, 6)
    # Boundaries D=1, k=1, and budgets zero are included above. D=0 or k=0
    # are deliberately excluded, exactly as in the polar-cap application.
    print(f"PASS: {count} integer discard cases; strict attained bound 4 versus old bound 6.")


def production_context():
    n, errors, d, geometric_height = 2**30, 534425000, 2**28-1, 4762450266467
    t, ell = n-errors, errors//500000+1
    s, a, heads, b = 24, 17, 3, 105
    rows, order_sum = heads*comb(8, 2), heads*6*7*8//3
    k = comb(s+2, 2)-rows
    gap = (a*comb(s+2, 2)*t - comb(a+2, 3)*n - s*(s+1)*(s+2)//3*d
           - a*rows*ell-order_sum*(t-ell-d))
    assert (rows, order_sum, k, gap) == (84, 336, 241, 452387951812)
    budget = a*(2*b-1)*n+s*geometric_height
    threshold = (gap-1)//k+1
    assert threshold == 1877128431
    old = 4*b-2+2*s*b+(k*budget+gap-1)//gap
    new = 4*b-2+2*s*b+(budget+threshold-1)//threshold
    assert old == new == 68381
    # Independence at equality of the interpolation degree bound, and failure
    # one degree below it, tested using two independent exact elimination codes.
    boundary = matrix([(0, 0), (1, 0), (2, 0)], [2, 2, 2], 5)
    below = matrix([(0, 0), (1, 0), (2, 0)], [2, 2, 2], 4)
    assert rank_mod(boundary, P2) == rank_rational(boundary) == 9
    assert rank_mod(below, P2) == rank_rational(below) == 8
    print("CONDITIONAL named-P2 quarter context: P=84, V=336, k=241, D=452387951812.")
    print("Rounded cost threshold 1877128431; both unit prices 68381. No new cutoff.")
    print("PASS: sharp distinct-collinear degree boundary ranks 9 and 8.")


if __name__ == "__main__":
    mixed_matrix_controls()
    translation_controls()
    integer_discard_controls()
    production_context()
