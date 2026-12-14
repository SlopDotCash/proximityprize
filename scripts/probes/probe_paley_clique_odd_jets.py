#!/usr/bin/env python3
"""Exact change-of-coordinate and resultant checks for the Paley clique odd jets."""

import argparse

if __name__ == "__main__":
    argparse.ArgumentParser(description=__doc__, allow_abbrev=False).parse_args()

from math import comb, factorial, isqrt

import sympy as sp

from probe_paley_shift_multiplicities import require


n, r = sp.symbols("n r")
half = sp.Rational(1, 2)
K = 2*n/r
C = -n*(n+1)/(r*(r-1))
F = 4*n**5 - 8*n**4 + 4*n**3 + 2*n**2 + 4*n - 3


def zero(value, label):
    require(sp.cancel(value) == 0, label)


def c(i):
    return sp.rf(half, i)/sp.rf(n, i)


def check_coordinates():
    # The transformed i-th derivative has a factor g^(weight-2i).
    # After stripping it, the remaining parameter is v=b*g.
    v = sp.Symbol("v")
    p0, p1, p2, r0, r1, r2, h0, h1 = sp.symbols("p0 p1 p2 r0 r1 r2 h0 h1")

    def first(m, f0, f1):
        return f1 + m*v*f0

    def second(m, f0, f1, f2):
        return f2 + 2*(m-1)*v*f1 + m*(m-1)*v**2*f0

    dp = first(n+1, p0, p1)
    ddp = second(n+1, p0, p1, p2)
    dr = first(r, r0, r1)
    ddr = second(r, r0, r1, r2)
    dh = first(2*r-4, h0, h1)
    zero(r0*(ddp-p2) - K*(dr*dp-r1*p1) - C*(ddr-r2)*p0, "second transvectant")
    zero(r*r0*(ddr-r2) - (r-1)*(dr**2-r1**2), "Hessian")
    zero(r*r0*(dh-h1) - (2*r-4)*(dr-r1)*h0, "cubic covariant")
    for j in range(6):
        for i in range(j+1):
            lhs = c(i)*sp.ff(-half-i, j-i)
            rhs = c(j)*sp.ff(-n-i, j-i)
            zero(lhs - rhs, f"coordinate change at {i},{j}")


def power_coefficient(coeffs, exponent):
    """Last coefficient of a formal power of a series with constant term one."""
    out = [sp.Integer(1)]
    for j in range(1, len(coeffs)):
        value = sum(((exponent+1)*i-j)*coeffs[i]*out[j-i] for i in range(1, j+1))
        out.append(sp.expand(value/j))
    return out


def check_parity(j):
    # P(0)=0 and P'(0)=R(0)=1. Fill all free derivative positions independently.
    P = [0, 1] + [sp.Symbol(f"p{i}") if i % 2 or i == j+1 else 0 for i in range(2, j+2)]
    R = [1] + [sp.Symbol(f"r{i}") if i % 2 == 0 or i == j else 0 for i in range(1, j+1)]
    ode = sum(comb(j-1, i)*(R[i]*P[j+1-i] - K*R[i+1]*P[j-i] - C*R[i+2]*P[j-1-i])
              for i in range(j-1))
    # At i=j-1 the term containing R^(j+1) is multiplied by P(0).
    ode += R[j-1]*P[2] - K*R[j]*P[1]
    zero(ode - P[j+1] + (K + (j-1)*C)*R[j], f"ODE derivative {j}")
    U = [sp.sympify(P[i+1])/factorial(i+1) for i in range(j+1)]
    power = power_coefficient(U, n-1)
    reciprocal = power_coefficient(U, -1)
    jet = sum(sp.sympify(R[i])*power[j-i]/factorial(i) for i in range(j+1))
    jet -= c(j)*reciprocal[j]
    zero(factorial(j+1)*jet - (j+1)*R[j] - (n-1+c(j))*P[j+1], f"odd jet {j}")


def check_resultants():
    r_field = -n*(n-1)-half
    expected = {3: 2**12 * 3**5 * 7, 5: 2**16 * 3**8 * 5 * 7**2 * 2440140497}
    for j in (3, 5):
        coefficient = (j+1) + (n-1+c(j))*(K+(j-1)*C)
        numerator = sp.fraction(sp.cancel(coefficient.subs(r, r_field)))[0]
        require(sp.Poly(numerator, n, domain=sp.ZZ).content() == 1, "primitive numerator")
        value = abs(sp.resultant(F, numerator, n))
        require(value == expected[j], f"resultant for J_{j}")
        print(f"|Res(F, B_{j})| = {value}")
    twice_s = 2*(3*r_field-6-(n+1))
    value = abs(sp.resultant(F, twice_s, n))
    require(value == 2**4 * 3 * 803987, "weight resultant")
    print(f"|Res(F, 2s)| = {value}")
    for p in (803987, 2440140497):
        require(all(p % i for i in range(2, isqrt(p)+1)), "composite resultant factor")
    require(803987 % 4 == 3, "weight congruence")
    p = 2440140497
    d = (p-1)//2
    size = (1+isqrt(1+4*d))//2
    slack = d-size*(size-1)
    residue = int(F.subs(n, size)) % p
    require((size, slack, residue) == (34930, 278, 1076644602), "exceptional prime")
    print(f"p={p}: n={size}, r={slack}, F(n) mod p={residue}")


def check_endpoint_identities():
    # Y = 6 R^2 E_2. The coefficients of RB and RR'' match term by term.
    second = n-1+c(2)
    multiplier = 3+second*(K+C)
    coefficient = 3*(n-1)*K + second*(K**2-K)
    coefficient += sp.Rational(3, 2)*((n-1)*(n-2)/2-c(2))*K**2
    zero((coefficient + multiplier*(r-1)/r).subs(r, -n*(n-1)-half), "quadratic covariant")

    # At a centered root normalize P'=R=1. B and B' are the only new ODE terms.
    b0, b1, r2, r3 = sp.symbols("b0 b1 r2 r3")
    third = n-1+c(3)
    u = -3/second-K-C
    w = (-4/third-K-2*C)/2
    zero(3*r2+second*((K+C)*r2+b0) - second*(b0-u*r2), "centered order two")
    zero(4*r3+third*((K+2*C)*r3+2*b1) - 2*third*(b1-w*r3), "centered order three")

    # The correction identity uses arbitrary u,w with u nonzero.
    u, w, R, dR, H, dH, B, dB = sp.symbols("u w R dR H dH B dB")
    correction = 2*w*(r-2)/(r*u)
    T = r*R*dH - (2*r-4)*dR*H
    W = R*dB - (r-4)*dR*B/r
    Z2 = R*B-u*H/r
    Z3 = W-w*dH/r+correction*dR*B
    zero(R*Z3 - (R*W-w*T/r**2+correction*dR*Z2), "cubic correction")

    # Strip off t^(weight-2) from each singly differentiated expression at infinity.
    t = sp.Symbol("t")
    reciprocal = {dR: r*t*R-dR, dH: (2*r-4)*t*H-dH, dB: (r-4)*t*B-dB}
    zero(T.xreplace(reciprocal)+T, "cubic inversion")
    zero(Z3.xreplace(reciprocal)+Z3-correction*r*t*Z2, "corrected inversion")


def check_endpoint_primes():
    second, third = n-1+c(2), n-1+c(3)
    u, w = -3/second-K-C, (-4/third-K-2*C)/2
    boundary = -2*n**2+n-6
    for expression, expected in (
        (second, 2**2 * 3**2 * 157),
        (third, 2**3 * 3**3 * 1907),
        (u, 2**7 * 3**3 * 6229),
        (w, 2**7 * 3**4 * 5**2 * 6263),
        (F, 2**2 * 3**2 * 6229),
    ):
        numerator = sp.fraction(sp.cancel(expression.subs(r, -n*(n-1)-half)))[0]
        require(abs(sp.resultant(numerator, boundary, n)) == expected, "boundary resultant")
    for p in (157, 1907, 6229, 6263, 293):
        require(all(p % i for i in range(2, isqrt(p)+1)), "boundary prime")
        if p != 293:
            require(isqrt(8*p-47)**2 != 8*p-47, "boundary discriminant")

    V = 4*n**4-4*n**2-3*n+3
    Z = n*(2*n**2+1)*(2*n**2-2*n+1)
    G = 4*n**4+8*n**3-4*n**2+n+3
    H = 8*n**4-8*n**3-8*n**2-4*n+3
    require(abs(sp.resultant(2*V-Z, G, n)) == 2**6 * 3**7 * 13 * 293, "double roots G")
    require(abs(sp.resultant(2*V-Z, H, n)) == 2**8 * 3**7, "double roots H")
    size = (1+isqrt(2*293-1))//2
    slack = (293-1)//2-size*(size-1)
    require((size, slack) == (12, 14) and 2*slack > size+5, "double-root exception")
    print("Reciprocal chart, cubic correction and seven endpoint resultants passed.")



if __name__ == "__main__":
    check_coordinates()
    for order in (3, 5):
        check_parity(order)
    check_resultants()
    check_endpoint_identities()
    check_endpoint_primes()
