#!/usr/bin/env python3
"""Exact eliminations in the Riccati proof of the Paley clique bound.

uv run --no-project --with sympy python scripts/probes/probe_paley_clique_riccati.py
"""

import argparse

if __name__ == "__main__":
    argparse.ArgumentParser(description=__doc__, allow_abbrev=False).parse_args()

import sympy as sp


def verify(ok, context):
    if not ok:
        raise ArithmeticError(context)


def indicial():
    """Reconstruct the four coefficients before evaluating field constants."""
    z, j, q, a, b, c, k, cap, l, tau, eta, u, v, w, e = sp.symbols(
        "z j q a b c k cap l tau eta u v w e")
    drift = q*z-z**2
    y = j+z
    left = b+l*z
    hessian = c+(a-2*tau*j)*z-tau*z**2
    f = b-u*c
    g = l-u*a+2*v*j
    form = f+g*z+v*z**2
    h, i = q*g+2*f, 2*q*v+g

    def op(poly, index):
        return sp.expand(drift*sp.diff(poly, z)+(2*z-index)*poly)

    first = op(form, 0)
    verify(sp.expand(first-h*z-i*z**2) == 0, "first operator")
    ode = sp.expand(op(first, 1)-k*y*first-(cap*a+l)*z*form)
    eq = sp.expand(drift*sp.diff(left, z)+(y-2+eta*y)*left
                   - w*(drift*sp.diff(hessian, z)+(2*y-2)*hessian)-e*form)
    verify(sp.expand(ode.coeff(z, 1) - (h*(q-1-k*j)-(cap*a+l)*f)) == 0, "P1")
    verify(sp.expand(ode.coeff(z, 2) - (i*(2*q-1-k*j)+(1-k)*h-(cap*a+l)*g)) == 0,
           "P2")
    verify(sp.expand(eq.coeff(z, 0)-((j-2+eta*j)*b-w*(2*j-2)*c-e*f)) == 0, "Q0")
    verify(sp.expand(eq.coeff(z, 1)-((q+j-2+eta*j)*l+(1+eta)*b
           -w*((q+2*j-2)*(a-2*tau*j)+2*c)-e*g)) == 0, "Q1")


def certificate():
    n, j, a, s = sp.symbols("n j a s")
    factors = set()

    def exclude(poly):
        verify(poly != 0 and poly.free_symbols <= {n}, ("bad exclusion", poly))
        # Nonzero integer contents cost only finitely many primes.
        factors.update(f for f, _ in sp.factor_list(poly, n)[1])

    def num(expr):
        top, bottom = sp.fraction(sp.together(expr))
        exclude(bottom)
        return top

    def unit(expr):
        value = sp.factor(expr)
        exclude(num(value))
        return value

    r = unit(-n*(n-1)-sp.S.Half)
    k = unit(2*n/r)
    cap = unit(-n*(n+1)/(r*(r-1)))
    l2 = unit(n-1+sp.rf(sp.S.Half, 2)/sp.rf(n, 2))
    l3 = unit(n-1+sp.rf(sp.S.Half, 3)/sp.rf(n, 3))
    tau = unit((r-1)/r)
    u = unit(-3/l2-k-cap)
    v = unit(u*tau)
    w = sp.factor((-4/l3-k-2*cap)/2)
    num(w)  # No inversion of the numerator of w.
    eta = sp.factor(2*w*(r-2)/(r*u)-(r-4)/r)
    c1 = unit(1/v+1/k)
    c2 = sp.factor((2*v-u+v*cap/k)/v)
    unit(u+c2/c1)
    unit((1+v/k)*w*(r-2)/r-(2*v-u+v*cap/k)*eta)
    verify(sp.cancel(c2-(2*r-n-5)/(2*(r-1))) == 0, "first row at infinity")
    verify(sp.cancel(w*(r-2)/r*2*(r-1)-v*(eta+(r-4)/r)*r) == 0,
           "second row at infinity")

    b = -cap*j*(j-1)
    c = j*(j-1)-tau*j**2
    f = b-u*c
    e0 = (j-2+eta*j)*b-w*(2*j-2)*c
    exclude(sp.resultant(num(sp.cancel(f/j)), num(sp.cancel(e0/j)), j))
    l = sp.factor((2*j-2-c2*a)/c1)
    e = sp.factor((eta*l+w*(r-2)*a/r)/v)
    q, g = a+1-2*j, l-u*a+2*v*j
    h, i = q*g+2*f, 2*q*v+g
    p1, p2, q0, q1 = map(num, [
        h*(q-1-k*j)-(cap*a+l)*f,
        i*(2*q-1-k*j)+(1-k)*h-(cap*a+l)*g,
        e0-e*f,
        (q+j-2+eta*j)*l+(1+eta)*b-w*((q+2*j-2)*(a-2*tau*j)+2*c)-e*g,
    ])
    remaining = []
    for poly, target in zip((p1, p2, q1), (5, 3, 3)):
        res = sp.resultant(poly, q0, a)
        verify(res != 0, "zero first resultant")
        other = []
        for factor, mult in sp.factor_list(res, j, n)[1]:
            if not factor.has(j):
                exclude(factor)
            elif factor not in (j, j-1):
                other.append(factor**mult)
        product = sp.prod(other)
        verify(sp.degree(product, j) == target, "unexpected degree after eliminating a")
        remaining.append(product)
    # At the first quartic the exceptional multiplicities are too large.
    quartic = 4*n**4+8*n**3-4*n**2+n+3
    verify(sp.Poly(quartic, n).is_irreducible, "quartic field")
    def check_reduction(expression, shape, label):
        poly = sp.Poly(expression, j)
        verify(sp.rem(poly.LC(), quartic, n) != 0, label + " degree")
        verify(sp.rem(expression-poly.LC()*shape, quartic, n) == 0, label)
    check_reduction(sp.numer(sp.cancel(f/j)), j-r/2, "first multiple root")
    check_reduction(remaining[1], (j-r/2)**2*(j-r/2+1), "remaining multiple roots")
    print("Checked the multiplicities on the exceptional quartic.")
    r12 = sp.resultant(remaining[0], remaining[1], j)
    r23 = sp.resultant(remaining[1], remaining[2], j)
    verify(r12 != 0 and r23 != 0, "zero second resultant")
    exclude(sp.gcd(r12, r23))

    # The odd coefficients are used only on the exceptional quintic.
    quintic = 4*n**5-8*n**4+4*n**3+2*n**2+4*n-3
    verify(sp.Poly(quintic, n).is_irreducible, "quintic field")
    verify(sp.rem(sp.fraction(u)[0], quintic, n) == 0, "quintic forces u=0")
    for index in (3, 5, 7):
        cj = sp.rf(sp.S.Half, index)/sp.rf(n, index)
        test = index+1+(n-1+cj)*(k+(index-1)*cap)
        top = sp.fraction(sp.factor(test))[0]
        primitive = sp.Poly(top, n).primitive()[1].as_expr()
        res = abs(sp.resultant(quintic, primitive, n))
        verify(res != 0, "odd coefficient")
        if index == 7:
            verify(res == 2**20*3**11*5**2*7**2*251*883*425899752360787,
                   "seventh coefficient")

    # Reduction modulo 2n²-n+6+s gives a linear polynomial in n.
    modulus = 2*n**2-n+6+s
    low = {
        10*n**3-7*n+6: (2, -(10*s+69)*n-5*s-18),
        4*n**3-4*n+3: (1, -(2*s+15)*n-s-3),
        4*n**4+8*n**3-4*n**2+n+3: (2, -(12*s+69)*n+2*s**2+23*s+72),
        6*n**4-8*n**3+8*n-3: (4, (4*s+51)*n+6*s**2+77*s+234),
        8*n**4+16*n**3-8*n**2-16*n+15: (1, -(12*s+87)*n+2*s**2+23*s+81),
        8*n**4-8*n**3-8*n**2-4*n+3: (1, -9*n+2*s**2+29*s+105),
    }
    verify(set(low) == {f for f in factors if sp.degree(f, n) in (3, 4)}, "lower list")
    for poly, (scale, target) in low.items():
        verify(sp.expand(scale*sp.rem(poly, modulus, n)-target) == 0, "lower congruence")
    for poly in sorted(factors, key=lambda item: (sp.degree(item, n), str(item))):
        a1 = sp.Poly(sp.rem(poly, modulus, n), n)
        linear = a1.nth(1)
        constant = a1.nth(0)
        verify(a1.degree() <= 1 and sp.degree(linear, s) <= 4
               and sp.degree(constant, s) <= 5, "remainder growth")
        verify(sp.gcd(linear, constant).is_number, "possible common coefficient root")
        if sp.degree(poly, n) <= 4:
            if poly == 8*n**4-8*n**3-8*n**2-4*n+3:
                verify(sp.expand(a1.as_expr()+9*n-2*s**2-29*s-105) == 0,
                       "parity exception")
            else:
                verify(linear != 0 and sp.degree(constant, s) <= sp.degree(linear, s)+1,
                       "order of lower-degree remainder")
        if sp.degree(poly, n) == 5:
            rem = sp.rem((2*n+1)*poly, modulus, n)
            verify(sp.expand(2*rem+3*n*(s+3)+2*s**3+39*s**2+265*s+624) == 0,
                   "quintic congruence")
        print(f"degree {sp.degree(poly, n)}: {poly}")
    exceptional = [poly for poly in factors if sp.degree(poly, n) > 5]
    verify(len(exceptional) == 1 and sp.degree(exceptional[0], n) == 10, "exception degree")
    left = -16*sp.rem(exceptional[0], modulus, n)
    a4 = 16*s**4+640*s**3+9276*s**2+55692*s+121905
    t3 = 1224*s**3+30510*s**2+227646*s+554850
    verify(sp.expand(left-a4*(n+s)-t3) == 0, "exceptional remainder")
    small = t3*(2*n-1-2*s)-a4*(2*s**2+2*s+6)
    verify(sp.expand(left*(2*n-1-2*s)-small-a4*modulus) == 0, "shorter congruence")
    print("Checked the two remainders for the degree-ten factor.")


if __name__ == "__main__":
    indicial()
    certificate()
