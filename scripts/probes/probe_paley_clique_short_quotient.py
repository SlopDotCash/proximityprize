#!/usr/bin/env python3
"""Exact checks for the Paley residual quotients through degree three.

uv run --no-project --with sympy python scripts/probes/probe_paley_clique_short_quotient.py
"""

import argparse

if __name__ == "__main__":
    argparse.ArgumentParser(description=__doc__, allow_abbrev=False).parse_args()

from math import isqrt

import sympy as sp


def verify(statement, context):
    if not statement:
        raise ArithmeticError(context)


def prime(n):
    return n > 1 and all(n % i for i in range(2, isqrt(n)+1))


def certificates():
    n = sp.Symbol("n")
    r = -n*(n-1) - sp.S.Half
    k = 2*n/r
    c = -n*(n+1)/(r*(r-1))
    l2 = n-1 + sp.rf(sp.S.Half, 2)/sp.rf(n, 2)
    l3 = n-1 + sp.rf(sp.S.Half, 3)/sp.rf(n, 3)
    u = -3/l2 - k - c
    w = (-4/l3 - k - 2*c)/2
    v = u*(r-1)/r
    lam = 2*w*(r-2)/(r*u)
    det = (1+v/k)*w*(r-2)/r - (2*v-u+v*c/k)*(lam-(r-4)/r)
    cases = []
    for name, rational in zip(["L2", "L3", "u", "w", "det"], [l2, l3, u, w, det]):
        numerator = sp.fraction(sp.factor(rational))[0]
        for s in (1, 2, 3):
            modulus = 2*n**2-n+6+s
            resultant = int(abs(sp.resultant(numerator, modulus, n)))
            verify(resultant > 0, "zero resultant")
            factors = sp.factorint(resultant)
            verify(all(prime(int(p)) for p in factors), "factor primality")
            verify(sp.prod(p**e for p, e in factors.items()) == resultant, "factorization")
            print(name, s, factors)
            for p in map(int, factors):
                if p <= 41 or p % 4 != 1:
                    continue
                disc = 1+8*(p-6-s)
                a = (1+isqrt(disc))//4
                if a >= 6 and modulus.subs(n, a) == p:
                    cases.append((name, s, p, a))
    verify(cases == [("u", 1, 12097, 78)], "unexpected characteristic")


def differential_checks():
    r, k, c, u, w, a, b, z, h = sp.symbols("r k c u w a b z h")
    v = u*(r-1)/r
    lam = 2*w*(r-2)/(r*u)
    t = sp.Symbol("t")
    residual = a*t + b*t**2/2
    hessian = r*residual*b - (r-1)*sp.diff(residual, t)**2
    z2 = residual*z-u*hessian/r
    z3 = (-(r-4)*a*z/r - w*sp.diff(hessian, t).subs(t, 0)/r + lam*a*z)
    # At a simple root P'/P=-(C R''+B)/(K R'), and D=Z2/P.
    remainder = sp.diff(z2, t).subs(t, 0) + z2.subs(t, 0)*(c*b+z)/(k*a)
    target = a*((1+v/k)*z + (2*v-u+v*c/k)*b)
    verify(sp.cancel(remainder-target) == 0, "derivative row")
    target = a*((lam-(r-4)/r)*z + w*(r-2)*b/r)
    verify(sp.cancel(z3-target) == 0, "cubic row")
    # A binomial residual in the normalized linear chart.
    r0 = h + a*t**6
    h6 = 6*r0*sp.diff(r0, t, 2)-5*sp.diff(r0, t)**2
    verify(sp.expand(h6-180*h*a*t**4) == 0, "binomial example")
    # Degree loss at a double root at infinity does not change the weight r.
    for r0 in (10, 12, 20):
        weight = r0+2
        residual = h + a*t**r0
        hessian = (weight*residual*sp.diff(residual, t, 2)
                   - (weight-1)*sp.diff(residual, t)**2)
        product = residual*b*t**(r0-2) - u*hessian/weight
        verify(sp.rem(product, t**(r0-2), t) == 0, "double root at infinity")
    verify(not any(prime(2*i*i-i+9) for i in (8, 12)), "small cubic cases")


def exceptional():
    p, n, r = 12097, 78, 42
    verify(prime(p) and p == 2*n*(n-1)+2*r+1, "field")
    f = lambda a: (4*a**5-8*a**4+4*a**3+2*a**2+4*a-3) % p
    verify(f(n) == 7468 and f(5971) == 0, "two different roots of the quadratic")
    verify((2*5971**2-5971+7) % p == 0, "second quadratic root")
    k = 2*n*pow(r, -1, p)
    c = -n*(n+1)*pow(r*(r-1), -1, p)
    l2 = n-1+3*pow(4*n*(n+1), -1, p)
    verify((3+l2*(k+c)) % p == 4622, "u is nonzero at n=78")
    print("p=12097, n=78: F(n)=7468; the common root is 5971.")


if __name__ == "__main__":
    certificates()
    differential_checks()
    exceptional()
