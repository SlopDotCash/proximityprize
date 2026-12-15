#!/usr/bin/env python3
"""Moment determinants for bracket powers of rank one and one residual degree.

uv run --no-project --with sympy python scripts/probes/probe_paley_rank_one_moments.py
"""

import argparse

if __name__ == "__main__":
    argparse.ArgumentParser(description=__doc__, allow_abbrev=False).parse_args()

from math import comb, gcd, prod

import sympy as sp

from probe_paley_shift_multiplicities import require


def equations(diagonal=False):
    field, m, n = sp.field("m,n", sp.QQ)
    if diagonal:
        n = m
    ring, u, t, l, v = sp.ring("u,t,l,v", field.to_domain())
    L, V = m*(m+1), n*(n+1)
    c = -m*n-1
    B = 3*(c+1)/(m+2)-3*(m-1)*c/(2*L)
    C = 3*c*(c+1)/(L*(m+2))
    D = -V*(3*m*n+2*n+1)/(2*L*(m+2))
    G = -3*V/(m*(m+2))
    eq2 = [(0, 2, 1, L), (1, 1, 1, 2*c), (2, 0, 1, V), (1, 0, 0, 2*(n+1))]
    eq3 = [(0, 3, 2, 1), (1, 2, 2, B), (2, 1, 2, C), (3, 0, 2, D),
           (2, 0, 1, G), (1, 0, 0, -G)]

    # Solve the Taylor comparisons for P in terms of Q.
    P = [ring.one]
    Q = [ring.zero, ring.one, u, t, l, v]
    powers = [ring.one]
    inverse = [ring.one]
    ck = field.one
    for k in range(1, 5):
        ck = ck*(c+k-1)/(m+k)
        powers.append(sum(Q[i+1]*powers[k-i]*((m+1)*i-k) for i in range(1, k+1))/k)
        inverse.append(powers[k]/ck)
        P.append(-sum(inverse[i]*P[k-i] for i in range(1, k+1)))

    def coeff(eq, k):
        return sum(P[i]*Q[j]*z*comb(d, h)*prod(range(i-a+1, i+1))*prod(range(j-b+1, j+1))
                   for a, b, d, z in eq for h in range(min(k, d)+1)
                   for i in range(a, min(4, a+k-h)+1) for j in [k-h+a+b-i])

    require(coeff(eq2, 0) == coeff(eq3, 0) == 0, "initial coefficients")
    e, f, g = coeff(eq2, 1), coeff(eq2, 2), coeff(eq3, 1)
    f4 = coeff(eq2, 3)
    E = 36*t**2+48*u*l-24*u**2*t+48*u*t-ring.one*V**2*(n-1)

    def row(poly):
        # Entries of degree zero are added once, as constants of the summed equations.
        require(all(sum((j+1)*k for j, k in enumerate(term)) <= 4 for term in poly),
                "a moment of weight above four")
        vals = [poly.coeff(1), poly.coeff(u**2), poly.coeff(u*t), poly.coeff(u*l),
                poly.coeff(t**2), poly.coeff(u**2*t), poly.coeff(u**4)]
        z = poly.coeff(u**3)
        vals[1] += 3*z/2
        vals[2] += 3*z
        vals[0] += (poly.coeff(u)*V/2 + poly.coeff(t)*V*(n-1)/6
                    + poly.coeff(l)*V*(n-1)*(n-2)/24
                    + poly.coeff(v)*V*(n-1)*(n-2)*(n-3)/120 - z*V**2/8)
        return vals

    def det(items):
        rows = [row(r)[:len(items)] for r in items]
        # Expand the alternating sum one row at a time.
        table = {0: field.one}
        for r in rows:
            update = {}
            for mask, val in table.items():
                for i, entry in enumerate(r):
                    if entry and not mask & (1 << i):
                        key = mask | (1 << i)
                        sign = (-1)**(mask >> i).bit_count()
                        update[key] = update.get(key, field.zero)+sign*val*entry
            table = update
        return table.get((1 << len(items))-1, field.zero)

    common = [e, u*e]
    last = common+[t*e, u**2*e, u*f, u*g]
    for rows in [common+[f], last+[E]]:
        yield det(rows).as_expr()
    if diagonal:
        yield det(last+[f4]).as_expr()


def invariants(poly, m, n, s, q):
    swap = poly.xreplace({m:n, n:m})
    plus = poly+swap
    minus = sp.exquo(poly-swap, m-n, m, n, domain=sp.ZZ)
    for entry in [plus, minus]:
        expr, rem, names = sp.symmetrize(entry, m, n, formal=True)
        require(not rem, "asymmetric polynomial")
        yield expr.xreplace({names[0][0]:s, names[1][0]:q})


def integer_poly(expr, *variables):
    # The supplied prefactors should cancel all variable denominators.
    return sp.Poly(sp.cancel(expr), *variables, domain=sp.ZZ).as_expr()


def resultant_gcd(a, b, c, x):
    return gcd(abs(int(sp.resultant(a, b, x))), abs(int(sp.resultant(a, c, x))))


def tests():
    m, n, s, q = sp.symbols("m n s q")
    j0, i0 = equations()
    j = integer_poly(j0*2*n**2*(m*n-1)*(m*n+1)**6/((m+1)**3*(n**2-1)*(m-1)), m, n)
    i = integer_poly(-i0*n**4*(m+2)*(m*n-1)*(m*n+1)**9/(2*(m+1)**5*(n**2-1)*(m-1)), m, n)
    require([sp.Poly(w, m, n).degree_list() for w in (j, i)] == [(8, 8), (14, 16)],
            "moment bidegrees")
    a, b = invariants(j, m, n, s, q)
    c, d = invariants(i, m, n, s, q)
    removed = 2**22*q**7*(q-1)**2*(q+1)**11*(q+2)*(q+4)**2*(2*q+5)**2
    h = integer_poly(sp.resultant(a, b, s)/removed, q)
    y, z = sp.resultant(a, c, s), sp.resultant(b, d, s)
    require([sp.degree(v, q) for v in (h, y, z)] == [20, 111, 88], "unequal degrees")
    require(resultant_gcd(h, y, z, q) ==
            2**1293*3**209*5**34*7**4*11**3*13**4*19**7*31**2*41, "unequal gcd")
    print("Unequal sides: degrees 20, 111, 88. Largest common prime 41.")

    # Independent diagonal evaluation, now including the fourth Taylor comparison.
    j1, i1, k1 = equations(True)
    require(sp.cancel(j1-j0.subs(n, m)) == 0 and sp.cancel(i1-i0.subs(n, m)) == 0,
            "diagonal specialization")
    w = (m-1)*(m**2-m+2)
    jd = integer_poly(j.subs(n, m)/w, m)
    id_ = integer_poly(i.subs(n, m)/w, m)
    den = 15*m**5*(m+2)*(m**2-2)*(m**2+1)**11
    kd = integer_poly(k1*den/(w*(m-1)*(m+1)**5), m)
    require([sp.degree(v, m) for v in (jd, id_, kd)] == [13, 27, 36], "equal degrees")
    require(resultant_gcd(jd, id_, kd, m) == 2**164*3**40*5*13**2*19*23*29*37*41,
            "equal gcd")
    print("Equal sides: degrees 13, 27, 36. Largest common prime 41.")


if __name__ == "__main__":
    tests()
