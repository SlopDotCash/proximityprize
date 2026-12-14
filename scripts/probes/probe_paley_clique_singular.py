#!/usr/bin/env python3
"""Exact identities over Q[n] modulo the degree-ten determinant factor."""

import argparse

if __name__ == "__main__":
    argparse.ArgumentParser(description=__doc__, allow_abbrev=False).parse_args()
from math import comb

import sympy as sp

n = sp.Symbol("n")
M = sp.Poly(32*n**10 - 96*n**9 - 48*n**8 + 384*n**7 + 36*n**6 - 804*n**5
            + 394*n**4 + 48*n**3 - 54*n**2 - 252*n + 135, n, domain=sp.QQ)


def check(ok, name):
    if not ok:
        raise ArithmeticError(name)


class Field:
    def __init__(self, x):
        if isinstance(x, Field):
            self.p = x.p
        elif isinstance(x, sp.Poly):
            self.p = x.rem(M)
        else:
            self.p = sp.Poly(x, n, domain=sp.QQ).rem(M)

    def __add__(self, other):
        return Field(self.p + Field(other).p)

    __radd__ = __add__

    def __neg__(self):
        return Field(-self.p)

    def __sub__(self, other):
        return self + (-Field(other))

    def __rsub__(self, other):
        return -self + other

    def __mul__(self, other):
        return Field(self.p * Field(other).p)

    __rmul__ = __mul__

    def __truediv__(self, other):
        return self * Field(Field(other).p.invert(M))

    def __rtruediv__(self, other):
        return Field(other) / self

    def __pow__(self, k):
        return Field(self.p ** k)

    def __eq__(self, other):
        return (self - other).p.is_zero


def formal():
    """Check the two substitutions and the derivative by polynomial comparison."""
    x = sp.Symbol("X")
    y, t = sp.symbols("y t")
    a, b, u, v, k, cap, eta, w, tau, rho, lead = sp.symbols(
        "a b u v k C eta w tau rho lead")
    theta, mu, z, f = [sp.Function(name)(x) for name in ("theta", "mu", "Z", "W")]

    def deriv(expr):
        return sp.diff(expr, x)+sp.diff(expr, y)*(t-y*y)+sp.diff(expr, t)*(
            -y*t+lead*theta*t+z*y+f)

    def op(expr):
        return deriv(expr)+(2*y-theta)*expr

    def zero(expr, name):
        check(sp.expand(expr) == 0, name)

    g = b-u
    ell = cap+b
    left = b*t+a*theta*y+mu
    hes = t-tau*y*y
    form = g*t+a*theta*y+mu+v*y*y
    j = ell*t+a*theta*y+mu
    cubic = deriv(left)+(1+eta)*y*left-w*(deriv(hes)+2*y*hes)-rho*theta*form
    zero(cubic-((b-w)*lead+a-rho*g)*theta*t
         - (eta*b-w*(1-2*tau))*t*y-(a*eta-rho*v)*theta*y*y
         - ((b-w)*z+a*theta.diff(x)-rho*a*theta**2+(1+eta)*mu)*y
         - ((b-w)*f+mu.diff(x)-rho*theta*mu), "third order substitution")
    h, d, e = g+2*v, a-v, g*(lead-1)+a
    hh = g*z+a*(theta.diff(x)-theta**2)+2*mu
    ii = g*f+mu.diff(x)-theta*mu
    first = h*y*t+d*theta*y**2+e*theta*t+hh*y+ii
    zero(op(form)-first, "first derivative")
    q2 = h-ell*g
    q12 = h*(lead-1)+2*d+(1-k)*e-a*(ell+g)
    q11 = h*z+d*(theta.diff(x)-theta**2)+(1-k)*hh-v*mu-a*a*theta**2
    q02 = e*(theta.diff(x)+(lead-1)*theta**2)+hh-(ell+g)*mu
    q01 = h*f+e*z*theta+hh.diff(x)-theta*hh+(2-k)*ii-2*a*theta*mu
    q00 = e*f*theta+ii.diff(x)-theta*ii-mu**2
    quad = q2*t*t+q12*theta*y*t+q11*y*y+q02*t+q01*y+q00
    zero(op(first)-k*y*first-j*form-quad
         +(k*h+v*ell)*y*y*t+(k*d+a*v)*theta*y**3, "quadratic substitution")
    ratio = sp.Symbol("ratio")
    remainder = sp.Poly(sp.expand(deriv(quad)+(2*y-ratio*theta)*quad), y, t)
    check(remainder.total_degree() <= 2, "derivative degree")
    zero(remainder.coeff_monomial(t*t)-((2*lead-ratio)*q2+q12)*theta, "U squared")
    zero(sp.cancel(remainder.coeff_monomial(y*t)
         - (2*q2*z+q12*(theta.diff(x)+(lead-ratio)*theta**2)+2*q11+q02)), "YU")
    zero(sp.cancel(remainder.coeff_monomial(t)
         - (2*q2*f+q02.diff(x)+(lead-ratio)*theta*q02+q01)), "U")
    zero(remainder.coeff_monomial(y*y)
         - (q12*theta*z+q11.diff(x)+q01-ratio*theta*q11), "Y squared")
    print("Checked all formal differential expansions.")


def fourth_formal():
    def zero(expr, label):
        check(sp.cancel(expr) == 0, label)

    # Normalized centered root with P'=R=1, P''=R'=0.
    k, cap, u, x, c4 = sp.symbols("K C u x c4")
    p3, p4, p5, r2, r3, r4, b2 = sp.symbols("p3 p4 p5 r2 r3 r4 b2")
    t = sp.Symbol("t")
    p = t+p3*t**3/6+p4*t**4/24+p5*t**5/120
    residual = 1+r2*t*t/2+r3*t**3/6+r4*t**4/24
    bb = u*r2+sp.Symbol("b1")*t+b2*t*t/2
    ode = residual*p.diff(t, 2)-k*residual.diff(t)*p.diff(t)-(cap*residual.diff(t, 2)+bb)*p
    zero(ode.diff(t).subs(t, 0)-p3+(k+cap+u)*r2, "centered first derivative")
    p5_rhs = (k+3*cap)*r4+3*b2+(3*k+cap+u-3)*r2*p3
    zero(ode.diff(t, 3).subs(t, 0)-p5+p5_rhs, "centered third derivative")
    delta = sp.expand(p/t-1)
    positive = 1+(x-1)*delta+(x-1)*(x-2)/2*delta**2
    inv = 1-delta+delta**2
    jet = 120*sp.expand(residual*positive-c4*inv).coeff(t, 4)
    m = k+cap+u
    l4 = x-1+c4
    xi = (-5/l4-k-3*cap)/3
    y4 = -((3*k+cap+u-3)*m+10*(x-1)*m/l4
           + sp.Rational(10, 3)*((x-1)*(x-2)/2-c4)*m*m/l4)/3
    zero(jet.subs(p5, p5_rhs).subs(p3, m*r2)
         -3*l4*(b2-xi*r4-y4*r2**2), "centered fourth jet")

    # Normalized derivatives after removing g^(weight-2*order).
    r, v = sp.symbols("r v")
    rr = sp.symbols("r0:5")
    bb = sp.symbols("b0:3")

    def transform(seq, weight):
        return [sum(comb(j, i)*sp.ff(weight-i, j-i)*v**(j-i)*seq[i]
                    for i in range(j+1)) for j in range(len(seq))]

    at = 2*(r-5)/r
    dt = (r-4)*(r-5)/(r*(r-1))
    ct = 4*(r-3)/r
    et = 3*(r-2)*(r-3)/(r*(r-1))

    def h2(rr, bb):
        return rr[0]*bb[2]-at*rr[1]*bb[1]+dt*rr[2]*bb[0]

    def h4(rr):
        return rr[0]*rr[4]-ct*rr[1]*rr[3]+et*rr[2]**2

    tr = transform(rr, r)
    tb = transform(bb, r-4)
    zero(h2(tr, tb)-h2(rr, bb), "order two transvectant")
    zero(h4(tr)-h4(rr), "order four transvectant")
    xi, y4 = sp.symbols("xi psi")
    ze = (y4+dt*u-xi*et)/(u*u)
    zero((h2(rr, bb)-xi*h4(rr)-ze*bb[0]**2).subs(
        {rr[0]: 1, rr[1]: 0, bb[0]: u*rr[2]})
        -bb[2]+xi*rr[4]+y4*rr[2]**2, "centered covariant")

    # Quadratic coefficients after division by R^2.
    at, dt, ct, et, ze = sp.symbols("at dt ct et ze")
    y, t, a, b, mu, theta, theta1, z, lead, frac = sp.symbols(
        "Y U a b mu theta theta1 Z A frac")
    g = b-u
    val = b*t+a*theta*y+mu
    der = (b*lead+a)*theta*t+(b*z+a*theta1+mu)*y+sp.Symbol("constant")
    th = lead*theta*t+z*y+sp.Symbol("W")
    form = g*t+a*theta*y+mu+v*y*y
    # B''/R and R''''/R are affine linear in Y,U by (S1).
    quad = sp.expand(-at*y*der+dt*t*val+xi*ct*y*th-xi*et*t*t-ze*val**2-frac*form)
    zero(quad.coeff(t, 2)-dt*b+xi*et+ze*b*b, "U squared coefficient")
    zero(quad.coeff(t, 1).coeff(y, 1)
         -(-at*(b*lead+a)+dt*a+xi*ct*lead-2*ze*a*b)*theta, "UY coefficient")
    zero(quad.coeff(y, 2)-((-at*b+xi*ct)*z-at*a*theta1-at*mu
                          -ze*a*a*theta**2-v*frac), "Y squared coefficient")
    # Include lower terms using raw derivative formula (S1).
    z1, w, w1, mu1, mu2, theta2 = sp.symbols(
        "Zprime W Wprime muprime musecond thetasecond")
    der_b = (b*lead+a)*theta*t+(b*z+a*theta1+mu)*y+b*w+mu1
    der_r = lead*theta*t+z*y+w
    du = der_r-y*t
    dy = t-y*y

    def raw(expr):
        derivs = ((theta, theta1), (theta1, theta2), (t, du), (y, dy),
                  (z, z1), (w, w1), (mu, mu1), (mu1, mu2))
        return sp.expand(sum(expr.diff(sym)*grad for sym, grad in derivs)+y*expr)

    quad_full = sp.expand(raw(der_b)-at*y*der_b+dt*t*val-xi*raw(der_r)
                          +xi*ct*y*der_r-xi*et*t*t-ze*val**2-frac*form)
    gamma = (b-xi)*lead+a
    t2 = (gamma*(theta1+lead*theta**2)+(b-xi)*z+a*theta1
          +(1+dt-2*ze*b)*mu-g*frac)
    t1 = (gamma*theta*z+(b-xi)*z1+a*theta2+mu1+(1-at)*(b*w+mu1)
          +xi*(ct-1)*w-2*ze*a*theta*mu-a*theta*frac)
    zero(quad_full.coeff(t, 1).subs(y, 0)-t2, "U term")
    zero(quad_full.coeff(y, 1).subs(t, 0)-t1, "Y term")
    zero(quad_full-quad_full.subs({t: 0, y: 0})-t2*t-t1*y
         -quad+quad.subs({t: 0, y: 0})+quad.coeff(t, 1).subs(y, 0)*t
         +quad.coeff(y, 1).subs(t, 0)*y, "quadratic terms unchanged")
    print("Checked centered fourth jet, covariants and lower linear terms.")


def fourth_constants(x, r, k, cap, l2, u, tau, v, a, b, lead, z1, z2, zm, q2, q12, q11):
    c4 = 105/(16*x*(x+1)*(x+2)*(x+3))
    l4 = x-1+c4
    m = -3/l2
    xi = (-5/l4-k-3*cap)/3
    y4 = -((3*k+cap+u-3)*m+10*(x-1)*m/l4
           +10*((x-1)*(x-2)/2-c4)*m*m/(3*l4))/3
    at = 2*(r-5)/r
    dt = (r-4)*(r-5)/(r*(r-1))
    ct = 4*(r-3)/r
    et = 3*(r-2)*(r-3)/(r*(r-1))
    ze = (y4+dt*u-xi*et)/(u*u)
    ratio4 = (dt*b-xi*et-ze*b*b)/q2
    check(-at*(b*lead+a)+dt*a+xi*ct*lead-2*ze*a*b == ratio4*q12,
          "UY cancellation")
    # Coefficients of theta', theta^2, mu, omitting the -v*F4/D term.
    row = [(-at*b+xi*ct)*z1-at*a-ratio4*q11[0],
           (-at*b+xi*ct)*z2-ze*a*a-ratio4*q11[1],
           (-at*b+xi*ct)*zm-at-ratio4*q11[2]]
    # At a simple root of D, mu and F4/D have at most simple poles.
    check(row[1] != row[0], "simple D excluded")
    # At a double root of R and D, both leading terms are computable.
    mu2 = -2*(cap+b)-4*a
    f2 = -2*cap-u*(2-4*tau)
    frac2 = 4*(-dt*cap-xi*et-ze*cap*cap)/f2
    check(-2*row[0]+4*row[1]+mu2*row[2]-v*frac2 != 0, "common D,R excluded")
    print("Checked UY cancellation and both root exclusions modulo the determinant.")
    return xi, ratio4, row


def final_elimination(xi, ratio4, row, a, b, g, v, lead, z1, z2, s12,
                      q2, q12, q11, q02, q01, ratio):
    """L/m^2 and H/m^2 have degrees <=4,3 in the multiplicity m."""
    def leading(m):
        ae = -s12[0]+m*s12[1]
        qe = -q11[0]+m*q11[1]
        q01e = 2*q01[0]-m*q01[1]+m**2*q01[2]
        ze0 = m*z2-z1
        ce = q12*m*ze0-(2+m*ratio)*qe+q01e
        lead_l = q2*ce*ce-q12*m*ae*ce+m*qe*ae*ae
        frac4 = (-row[0]+m*row[1])/v
        gamma = (b-xi)*lead+a
        t2 = gamma*(lead*m-1)+(b-xi)*ze0-a-g*frac4-ratio4*(-q02[0]+m*q02[1])
        t1 = gamma*m*ze0-2*((b-xi)*ze0-a)-frac4*a*m-ratio4*q01e
        return lead_l, ae*t1-ce*t2

    # Interpolate over the determinant number field. Low coefficients first.
    def interpolate(vals):
        out = [Field(0)]*len(vals)
        for i, val in enumerate(vals):
            basis = [Field(1)]
            for j in range(len(vals)):
                if i != j:
                    left = basis+[Field(0)]
                    right = [Field(0)]+basis
                    basis = [(r-j*l)/(i-j) for l, r in zip(left, right)]
            out = [a0+val*b0 for a0, b0 in zip(out, basis)]
        return out

    values = [leading(m) for m in range(5)]
    first = interpolate([pair[0] for pair in values])
    second = interpolate([pair[1] for pair in values])
    check(first[-1] != 0 and second[-1] == 0 and second[-2] != 0, "degrees")
    second.pop()
    while second:
        while len(first) >= len(second):
            ratio_coeff = first[-1]/second[-1]
            offset = len(first)-len(second)
            for i, coeff in enumerate(second):
                first[offset+i] -= ratio_coeff*coeff
            while first and first[-1] == 0:
                first.pop()
        first, second = second, first
    check(len(first) == 1, "common multiplicity polynomial")
    print("Checked coprimality of the quartic and cubic multiplicity equations.")


def certificate():
    check(M.is_irreducible, "degree-ten factor is not irreducible")
    x = Field(n)
    r = -x*(x-1)-sp.Rational(1, 2)
    s = 2*r-x-5
    k = 2*x/r
    cap = -x*(x+1)/(r*(r-1))
    l2 = x-1+3/(4*x*(x+1))
    l3 = x-1+15/(8*x*(x+1)*(x+2))
    u = -3/l2-k-cap
    w = (-4/l3-k-2*cap)/2
    tau = (r-1)/r
    v = u*tau
    eta = 2*w*(r-2)/(r*u)-(r-4)/r
    a = 1/(1/v+1/k)
    b = -a*s/(2*(r-1))
    rho = eta*a/v
    check((2*v-u+v*cap/k)/v == s/(2*(r-1)), "first row")
    check(eta*b+w*(r-2)/r == 0, "second row")
    check(b != w and b != u, "nondegenerate leading coefficients")
    g = b-u
    ell = cap+b
    lead = (rho*g-a)/(b-w)
    check(lead*s == 3*(r-2), "third equation leading coefficient")
    # Coefficients indexed by theta', theta^2, mu.
    z1, z2, zm = -a/(b-w), rho*a/(b-w), -(1+eta)/(b-w)
    # Coefficients indexed by mu', theta mu.
    w1, w2 = -1/(b-w), rho/(b-w)
    h, d, e = g+2*v, a-v, g*(lead-1)+a
    h1, h2, hm = g*z1+a, g*z2-a, g*zm+2
    i1, i2 = g*w1+1, g*w2-1
    check(k*h+v*ell == 0 and k*d+a*v == 0, "cubic cancellations")
    q2 = h-ell*g
    q12 = h*(lead-1)+2*d+(1-k)*e-a*(ell+g)
    check(q2 != 0, "leading coefficient")
    q11 = [h*z1+d+(1-k)*h1, h*z2-d+(1-k)*h2-a*a, h*zm+(1-k)*hm-v]
    q02 = [e+h1, e*(lead-1)+h2, hm-ell-g]
    # Coefficients of theta'', theta theta', theta^3, mu', theta mu.
    q01 = [h1, e*z1+2*h2-h1, e*z2-h2, h*w1+hm+(2-k)*i1,
           h*w2+e*zm-hm+(2-k)*i2-2*a]
    ratio = 2*lead+q12/q2
    m_inf = b*r*(r-1)
    q11_inf = -s*q11[0]+s*s*q11[1]+m_inf*q11[2]
    check(q12*s == -4*(r-1)*q2 and q11_inf == 4*(r-1)**2*q2,
          "double root at infinity")
    print("Checked third order, quadratic and residue identities.")
    # YU coefficient of the derivative minus ratio*theta*Q.
    s12 = [2*q2*z+q12*t+2*qi+qj
           for z, t, qi, qj in zip((z1, z2, zm), (1, lead-ratio, 0), q11, q02)]
    xi, ratio4, row = fourth_constants(x, r, k, cap, l2, u, tau, v, a, b, lead,
                                        z1, z2, zm, q2, q12, q11)
    final_elimination(xi, ratio4, row, a, b, g, v, lead, z1, z2, s12,
                      q2, q12, q11, q02, q01, ratio)

    # The indicial equation Q0 has degree at most three in j.
    def local(j):
        multiplicity = 2*j-2
        b0 = -cap*j*(j-1)
        c0 = j*(j-1)-tau*j**2
        f0 = b0-u*c0
        return (j-2+eta*j)*b0-w*multiplicity*c0-rho*multiplicity*f0

    check(all(local(j) == 0 for j in range(3)), "three roots of Q0")
    check(local(3) != 0, "nonzero cubic Q0")
    print("Checked the three roots and degree of Q0.")


if __name__ == "__main__":
    formal()
    fourth_formal()
    certificate()
