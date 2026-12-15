#!/usr/bin/env python3
"""Exact certificates for the unequal-side rank-one bound.

uv run --no-project --with sympy python scripts/probes/probe_paley_rank_one_unequal.py
"""

import argparse

if __name__ == "__main__":
    argparse.ArgumentParser(description=__doc__, allow_abbrev=False).parse_args()

from functools import cache
from itertools import combinations, permutations
from math import gcd, isqrt, prod

import sympy as sp

from probe_paley_shift_multiplicities import require

m, h = sp.symbols("m h")
a = m+1
s = -(m*(2*m-3)+h)/(2*m+1)
b = 2*m+2*s-2
k = -b/a
u, v = h/(a*m), 1/m
alpha = 3*u*(a-h)/(a+1)
beta = u*(a-h)*(2*h-a)/((a+1)*(a+2))
c = 2*m*(a-2)/a**2
f, g = u*(u-1)+alpha*m/a, v*(v-1)
E = ((4*m**2+7*m+3)*h**2-(6*m**3+13*m**2+2*m-3)*h+2*m**4+5*m**3-3*m)
Z = 3*h*a-2*m**2-m+3


def source(j):
    t = j*(j-1+2*u)
    l = j*(j-1+2/a)
    w = l*(j-2+4/a)-4*m*j/a**2
    mat = [
        [-2*f-u*t+alpha*l, -2*f-v*t, f-t],
        [k*(j-2-w/c), -2*k, j+k],
        [s*(s-1)*(j+1)/(a*m), j-1-2*(s-1)/a, 0],
    ]
    ((p, q, r), (x, y, z), (l, w, _)) = mat
    return z*(q*l-p*w)+r*(x*w-y*l)


def residual(j):
    t = (s-1)*(2*m-(j-1)*s)/(a*m*(j+1))
    l = -k+beta*(j-1)*(j-2)/g
    return g*(l-2-2*t)-j*(j-1+2*v)*(l+u+v*t)+alpha*j*(j-1)


def reduce_equation(expr):
    num, den = sp.cancel(sp.together(expr)).as_numer_denom()
    units = (m, m-1, a, m+2, m+3, 2*m+1)

    def strip(poly):
        content, out = sp.Poly(poly, m, domain=sp.ZZ).primitive()
        require(content and set(sp.factorint(abs(int(content)))) <= {2, 3, 5}, content)
        for factor in units:
            z = sp.Poly(factor, m, domain=sp.ZZ)
            while out.rem(z).is_zero:
                out = out.exquo(z)
        return out.as_expr()
    require(strip(den) in (1, -1), ("denominator", den))
    r = strip(sp.resultant(E, num, h))
    rem = sp.Poly(sp.prem(num, E, h), h)
    require(rem.degree() <= 1, ("remainder", rem))
    return r, rem.nth(1), rem.nth(0)


def candidates(A, B):
    x, u1, w1 = A
    y, u2, w2 = B
    z = sp.expand(u1*w2-u2*w1)
    value = gcd(*(int(sp.resultant(i, j, m)) for i, j in ((x, y), (x, z), (y, z))))
    require(value, "vanishing integer certificate")
    return value, x, y


@cache
def prime(p):
    """Prove primality recursively by the Lucas criterion."""
    if p < 5000:
        require(p > 1 and all(p % i for i in range(2, isqrt(p)+1)), ("small prime", p))
        return
    factors = factor(p-1)
    for q in factors:
        # Each prime power in p-1 must divide the order of some unit.
        require(any(pow(w, p-1, p) == 1 and pow(w, (p-1)//q, p) != 1
                    for w in range(2, 200)), ("Lucas", p, q))


def factor(n):
    factors = {int(q): int(e) for q, e in sp.factorint(n).items()}
    require(n > 0 and prod(q**e for q, e in factors.items()) == n, ("product", n))
    for q in factors:
        prime(q)
    return factors


def centering():
    require(sp.cancel((f*k-beta*c)/E) ==
            sp.cancel(2*h*(m-2)*(m-1)/(m**2*a**3*(m+2)*(m+3)*(2*m+1))), "equation E")
    det = (f-2*u)*(-2*k)+2*(f+u*v)*(1+k)
    require(sp.cancel(det+2*h*(m-2)*Z/(m**2*a**2*(m+2))) == 0, "center determinant")
    require(sp.expand(sp.resultant(E, Z, h) + m*(m-3)*a*(m+2)*(m+3)*(2*m+1)) == 0,
            "center resultant")


def large_slack():
    rows = [reduce_equation(source(i)) for i in range(2, 6)]
    cols = [reduce_equation(residual(i)) for i in range(2, 6)]
    small = []
    for i, A in enumerate(rows, 2):
        counts = []
        for j, B in enumerate(cols, 2):
            value, x, y = candidates(A, B)
            primes = [p for p in factor(value) if p >= 35]
            counts.append(len(primes))
            for p in primes:
                common = sp.gcd(sp.Poly(x, m, modulus=p), sp.Poly(y, m, modulus=p))
                require(common.degree() in (0, 1), ("modular gcd", i, j, p))
                if common.degree() == 0:
                    continue
                z = -int(common.nth(0))*pow(int(common.nth(1)), -1, p) % p
                if z >= 3 and 4*z*z-2*z+5 <= p:
                    small.append((i, j, p, z))
                    require(p < 4*z*z+6*z+9, ("large slack", i, j, p, z))
        print(f"Source order {i}, prime counts {counts}")
    require(small == [(2, 5, 79, 4), (3, 2, 61, 3)], ("small roots", small))


def quadratic_residual():
    spec = -2*m**2-m-2
    J = sp.exquo(E.subs(h, spec).expand(), 2*m+1, m, domain=sp.ZZ)
    num, den = sp.cancel(residual(a).subs(h, spec)).as_numer_denom()
    require(sp.expand(den-m**2*a*(m+2)*(m+3)) == 0, "quadratic denominator")
    value = abs(int(sp.resultant(J, num, m)))
    require(factor(value) == {2: 19, 3: 11, 7: 2, 79: 1, 4519: 1}, "quadratic resultant")
    eligible = []
    for p in (79, 4519):
        for z in range(3, isqrt(p//4)+1):
            d = 2*z*z+z+3
            if 2*d < p and (p-1) % d == 0 and int(J.subs(m, z)) % p == 0:
                eligible.append((p, z, (p-1)//d))
    require(eligible == [(79, 4, 2)], ("quadratic residual", eligible))


def orbit():
    # Three source points are at infinity, zero and one.
    p = 79
    pairs = set()
    for x, y in combinations(range(2, p), 2):
        rows = (0, 1, x, y)
        fibers = {}
        for z in range(2, p):
            if z not in rows:
                key = tuple(pow(z-t, 39, p) for t in rows)
                fibers.setdefault(key, []).append(z)
        for targets in fibers.values():
            for chosen in combinations(targets, 10):
                pairs.add((rows, chosen))
    A, B = (0, 1, 29, 30), (3, 6, 24, 27, 41, 43, 53, 56, 66, 68)
    images = set()
    for x, y in permutations(A, 2):
        def move(sites):
            return tuple(sorted((z-x)*pow(y-x, -1, p) % p for z in sites))
        images.add((move(A), move(B)))
    require(len(pairs) == 6 and pairs == images, "orbit")
    print("The only exceptional sizes give six normalized pairs at p=79, all in one orbit.")


if __name__ == "__main__":
    centering()
    large_slack()
    quadratic_residual()
    orbit()
