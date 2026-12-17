#!/usr/bin/env python3
"""Exact controls for the proved received-line occupancy reserve; not a proof substitute."""

from itertools import combinations, product
from math import comb
import resource
import sympy as s

resource.setrlimit(resource.RLIMIT_AS, (4 * 1024**3, 4 * 1024**3))
X, Y = s.symbols("X Y")


def data(poly, sites, received, d):
    poly = s.Poly(poly, X, Y, domain=s.QQ)
    weight = max(i + d * j for (i, j), _ in poly.terms())
    degree = poly.degree(Y)
    orders = []
    for x, y in zip(sites, received):
        coeff = {}
        for (i, j), c in poly.terms():
            for a in range(i + 1):
                for b in range(j + 1):
                    key = a, b
                    coeff[key] = coeff.get(key, 0) + c * comb(i, a) * x ** (i - a) * comb(
                        j, b
                    ) * y ** (j - b)
        orders.append(min(a + b for (a, b), c in coeff.items() if c))
    return weight, degree, orders


def main():
    # Exhaust all small integer occupancy and scaled contact choices.
    local = 0
    for w, u, v, b in product(range(9), range(7), range(7), range(1, 6)):
        if u > v:
            continue
        for a in range(b + 1):
            expr = b * (w - v) * (w - v - 1) + (v - u) * (2 * w - u - v - 1) * a
            assert expr >= 0
            local += 1
    sites = list(range(6))
    received = [x**3 for x in sites]
    cores = list(combinations(sites, 3))
    heads = [s.Poly(X**3 - s.prod(X - x for x in core), X) for core in cores]
    assert all(h.degree() <= 2 for h in heads)
    assert len({tuple(h.all_coeffs()) for h in heads}) == len(heads)
    polys = [Y - X**3, Y, Y - X**2, Y**2 - X**2 - 1]
    polys += [(X - 2) ** a * (Y - X**3) ** b for a in range(4) for b in range(1, 5)]
    polys += [(Y - X**2) ** b * (Y**2 - X**2 - 1) for b in range(1, 5)]
    checked = 0
    for poly in polys:
        W, degree, orders = data(poly, sites, received, 2)
        for p in range(1, 9):
            C = [set(core) for core in cores[:p]]
            assert all(len(a & b) <= 2 for a, b in combinations(C, 2))
            r = p - 1
            for u in range(r + 1):
                for v in range(u + 1, r + 1):
                    K = (v - u) * (u + v + 1)
                    L = 2 * (v - u) * r - K
                    if L < 0:
                        continue
                    A = r * (r - 1) * 2 - 2 * v * r * 3 + v * (v + 1) * len(sites)
                    for e in (0, 2, 4, 6):
                        loss = W + e * degree - sum(orders)
                        B = K * e - A
                        assert L * W + K * loss >= degree * B, (poly, p, u, v, e)
                        checked += 1
    # Exact multiplicity/content additivity, including excess contact at a coordinate factor.
    additive = 0
    for f, g in product(polys[:4], polys[4:8]):
        a = data(f, sites, received, 2)
        b = data(g, sites, received, 2)
        ab = data(s.Poly(f, X, Y) * s.Poly(g, X, Y), sites, received, 2)
        assert ab == (a[0] + b[0], a[1] + b[1], [x + y for x, y in zip(a[2], b[2])])
        additive += 1
    # Distinctness matters even with pairwise disjoint cores: three identical zero heads,
    # one site per core, P=Y, d=e=0, n=3. The claimed reserve would be -6 >= -2.
    W, b, orders = data(Y, [0, 1, 2], [0, 0, 0], 0)
    assert all(s.Poly(0, X).eval(x) == 0 for x in range(3))
    A = 2 * (2 - 1) * 0 - 2 * 1 * 2 * 1 + 1 * (1 + 1) * 3
    assert 2 * W + 2 * (W - sum(orders)) < b * (-A)
    # Remove all powers of two heads, preserving three actual section roots.
    sections = [(z + 1) * X + (z + 2) for z in range(3)]
    residual = s.Poly(s.prod(Y - q for q in sections), Y, X, domain=s.QQ)
    head_factors = [s.Poly(Y - h.as_expr(), Y, X, domain=s.QQ) for h in heads[:2]]
    parent = head_factors[0] ** 2 * head_factors[1] ** 3 * residual
    deflated = parent
    removed = 0
    for head in head_factors:
        while True:
            quotient, remainder = s.div(deflated, head)
            if not remainder.is_zero:
                break
            deflated = quotient
            removed += 1
    assert removed == 5 and deflated == residual
    assert all(s.expand(deflated.as_expr().subs(Y, q)) == 0 for q in sections)
    assert all(s.expand(parent.as_expr().subs(Y, q)) == 0 for q in sections)
    assert all(not s.div(deflated, h)[1].is_zero for h in head_factors)
    wp, bp, _ = data(parent.as_expr(), sites, received, 2)
    wh, bh, _ = data(deflated.as_expr(), sites, received, 2)
    assert wh <= wp - 2 * (bp - bh) and bp - bh == 5
    # Half's existing six-head selection offers no positive excess above minimum weight.
    n, d, e = 2**30, 2**29 - 1, 310289901
    c = n - e - 255
    for p in range(1, 8):
        r = p - 1
        for u in range(2 * r + 1):
            for v in range(u + 1, 2 * r + 1):
                K = (v - u) * (u + v + 1)
                L = 2 * (v - u) * r - K
                B = K * e - r * (r - 1) * d + 2 * v * r * c - v * (v + 1) * n
                if L >= 0:
                    assert B - L * d <= 0
    # Eight heads admit a positive reserve, but this does not repair the zero-head sector.
    r, u, v = 7, 4, 6
    K, L = (v - u) * (u + v + 1), 2 * (v - u) * r - (v - u) * (u + v + 1)
    B = K * e - r * (r - 1) * d + 2 * v * r * c - v * (v + 1) * n
    assert (L, K, B - L * d) == (6, 22, 89357598)
    print(
        f"local controls={local}; polynomial reserve controls={checked}; additive controls={additive}"
    )
    print(
        "Repeated powers, coordinate content, nonlinear factors and absent-distinctness control pass."
    )
    print("Deflation control removes all five head copies and preserves three section roots.")
    print(f"Half: p<=7 has no positive excess; p=8 yields excess/K={B - L * d}/{K}.")


if __name__ == "__main__":
    main()
