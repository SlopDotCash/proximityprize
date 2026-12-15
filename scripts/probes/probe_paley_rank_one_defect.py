#!/usr/bin/env python3
"""Exact compatibility tests for two rank-one locator differential equations.

uv run --no-project --with sympy python scripts/probes/probe_paley_rank_one_defect.py
"""

import argparse

if __name__ == "__main__":
    argparse.ArgumentParser(description=__doc__, allow_abbrev=False).parse_args()

from math import comb, prod

import sympy as sp

from probe_paley_shift_multiplicities import require


def leading():
    field, m, n = sp.field("m,n", sp.QQ)
    one = field.one
    L, V = m*(m+1), n*(n+1)

    def aux(x, y):
        return (x-1)*(x-2)*(4*x+3), 4*(x+2)*(y*(y+1)+3)-45
    M, G = aux(m, n)
    R, H = aux(n, m)
    D, J = G/M, V*(4*m+4*n-5)/M
    Z = 7*L*V+6*(L+V)-27
    require(1-J*(L+3)/V == -H/M and D-J*(V+3)/V == -R/M, "reverse residues")

    # Terms are indexed by derivative orders on P and Q.
    eq2 = [(0, 2, L), (1, 1, 3), (2, 0, V)]
    eq3 = [(1, 2, one), (2, 1, D), (3, 0, J)]

    def coefficient(terms, k, P, Q):
        # The contributing original degrees add to k+1 in both equations.
        return sum(s*prod(range(i-a+1, i+1))*prod(range(k+2-i-b, k+2-i))*P[i]*Q[k+1-i]
                   for a, b, s in terms for i in range(a, min(k, k+1-b)+1))

    P = [one, one]
    Q = [field.zero, one, -3/(2*L)]
    inverse = [one, -one]
    c = [one, 3/(2*(m+1))]
    tests = {}
    for k in range(2, 5):
        c.append(c[-1]*(2*k+1)/(2*(m+k)))
        z = -sum(P[i]*inverse[k-i] for i in range(1, k))
        # Differentiate the formal series (Q/X)^m to recover its next coefficient.
        q = (c[k]*z - sum(((m+1)*i-k)*Q[i+1]*c[k-i]*inverse[k-i]
                          for i in range(1, k))/k)/m

        def value(terms, w):
            return coefficient(terms, k, P+[w], Q+[q-c[k]*w/m])
        f, g = value(eq2, field.zero), value(eq3, field.zero)
        a, b = value(eq2, one)-f, value(eq3, one)-g
        require(a == 3*k+k*(k-1)*V-k*(k+1)*L*c[k]/m, ("slope A", k))
        require(b == k*(k-1)*(D+(k-2)*J), ("slope B", k))
        delta = a*g-b*f
        if k == 2:
            require(delta == 0, "second compatibility")
            require(a == G/(2*(m+2)), "second slope")
        if k == 3:
            require(P[2] == 3*M/(2*L*G) and Q[3] == 3*Z/(2*L**2*G), "quadratic terms")
            tests["a3"] = a
            tests["F"] = -delta*L**2*(m+2)*(m+3)*(4*m+3)*G/(27*(2*m*n+3))
            tests["singular"] = 24*(a*q+f*c[k]/m)
        if k == 4:
            tests["delta4"] = delta
            break
        P.append(-f/a)
        inverse.append(z-P[k])
        Q.append(q-c[k]*P[k]/m)
    tests["q4"] = Q[4]
    tests["G"] = G
    return m.as_expr(), n.as_expr(), {key: val.as_expr() for key, val in tests.items()}


def certificates():
    m, n, vals = leading()
    T = sp.Symbol("T")
    for key, degrees in (("a3", (2, 2)), ("F", (4, 4)), ("q4", (5, 4)),
                         ("delta4", (11, 9))):
        num, den = vals[key].as_numer_denom()
        require(sp.Poly(num, m, n, domain=sp.ZZ).degree_list() == degrees, ("degrees", key))
        a3 = vals["a3"].as_numer_denom()[0]
        for factor in [m, m+1, m+2, m+3, m+4, 4*m+3, vals["G"], a3]:
            if factor == a3 and key in ("a3", "F"):
                continue
            while sp.rem(den, factor, m, n) == 0:
                den = sp.exquo(den, factor, m, n)
        require(den.is_Rational and den != 0, ("denominator", key, den))

    L = m*(m+1)
    v = (27-6*L)/(7*L+6)

    def special(expr):
        poly = sp.Poly(expr, n, domain=sp.QQ.frac_field(m))
        return poly.rem(sp.Poly(n**2+n-v, n, domain=poly.domain)).as_expr()

    num, den = vals["singular"].as_numer_denom()
    sing = -27*(m-2)*(2*m-1)*(2*m+3)*(4*m+1)*(4*m+3)/(2*L**3*(m+2)*(7*L+6))
    require(sp.cancel(special(num)/special(den)-sing) == 0, "singular leading coefficient")
    require(sp.cancel(special(vals["G"])-15*(m-1)*(m-2)*(4*m+3)/(7*L+6)) == 0,
            "singular orientation")

    def transform(expr):
        x = sp.Poly(expr, n)
        return sum(c*T**i*(2*m)**(x.degree()-i) for (i,), c in x.terms())

    first = T**16*(T-1)**2*(T+1)**2*(T+3)**2*(2*T-9)**2
    second = T**4*(T-1)*(T+1)*(T+3)**2
    expected = {
        "F": (T**8*(T+1)*(T+3), first, first*(2*T-1)),
        "G": (T**2*(T+3), second*(2*T-9), second*(2*T+15)),
    }
    for f in ("F", "G"):
        rev = transform(vals[f].xreplace({m: n, n: m}))

        def eliminate(name):
            arg = transform(vals[name].as_numer_denom()[0])
            return sp.Poly(sp.resultant(rev, arg, m), T, domain=sp.ZZ)
        base = eliminate("F")
        for key, ref in zip(("a3", "q4", "delta4"), expected[f]):
            actual = base.gcd(eliminate(key)).primitive()[1]
            require(actual == sp.Poly(ref, T, domain=sp.ZZ), (f, key, actual))
            print(f"{f} reversed against {key}: gcd degree {actual.degree()}")


def collision():
    p = 29
    A, B = (0, 1, 2, 3), (6, 12, 19, 24)
    weights = (1, 1, 1, -1)
    for b in B:
        require(len({w*pow(b-a, 14, p) % p for a, w in zip(A, weights)}) == 1, b)
    coeffs = []
    for k in range(3):
        coeffs.append(sum(w*pow(prod(a-t for t in A if t != a), -1, p)
                          * comb(16, k)*pow(1-a, 16-k, p)
                          for a, w in zip(A, weights)) % p)
    require(coeffs == [0, 0, 27], ("source collision", coeffs))
    y = sum(pow(1-b, -1, p) for b in B) % p
    require(2*len(A)*2*y % p == 13, "residue")
    print("At p=29 the source at 1 is a double residual root and contributes residue 13.")


if __name__ == "__main__":
    certificates()
    collision()
