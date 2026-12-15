#!/usr/bin/env python3
"""Elimination and exact orbit checks for quadratic rank-one rectangles of slack one.

uv run --no-project --with sympy python scripts/probes/probe_paley_rank_one_slack.py
"""

import argparse

if __name__ == "__main__":
    argparse.ArgumentParser(description=__doc__, allow_abbrev=False).parse_args()

from itertools import combinations, permutations
from math import gcd, isqrt

import sympy as sp

from probe_paley_shift_multiplicities import require


def obstructions():
    field, x, y = sp.field("x,y", sp.QQ)
    X, Y = x.as_expr(), y.as_expr()
    m, n = x, -5/(2*x)
    L, V = m*(m+1), n*(n+1)
    B = 3*(7*L+6)/(4*L*(m+2))
    C = 45/(4*L*(m+2))
    D = -5*(2*m-5)*(13*m+10)/(16*m**3*L*(m+2))
    G = 15*(2*m-5)/(4*m**3*(m+2))

    # Terms of the two differential operators as (P order, Q order,
    # power of 1+z, coefficient). Work at a nonzero target root dilated to 1.
    second = [(0, 2, 1, L), (1, 1, 1, 3), (2, 0, 1, V), (1, 0, 0, 2*(n+1))]
    third = [(0, 3, 2, 1), (1, 2, 2, B), (2, 1, 2, C), (3, 0, 2, D),
             (2, 0, 1, G), (1, 0, 0, -G)]

    def derivative(series, order, i):
        if i < 0 or i+order >= len(series):
            return field.zero
        val = series[i+order]
        for j in range(1, order+1):
            val *= i+j
        return val

    def equation(terms, p, q, order):
        value = field.zero
        for left, right, power, scalar in terms:
            for t, scale in enumerate(((1,), (1, 1), (1, 2, 1))[power]):
                for i in range(order-t+1):
                    value += (derivative(p, left, i) * derivative(q, right, order-t-i)
                              * scalar * scale)
        return value

    # At stage k, append 0 or 1 as a trial coefficient, then solve the affine equations.
    one = field.one
    p, q = [one, y], [field.zero, one, -3*y/(2*L)]
    inv, c = [one, -y], [one, 3/(2*(m+1))]
    d, S = {}, {}

    def check_content(content, k):
        v = abs(int(content))
        require(v > 0, ("zero content", k))
        for prime in (2, 3, 5, 7, 11, 13, 17, 19):
            while v % prime == 0:
                v //= prime
        require(v == 1, ("nonunit content", k, v))

    def check_units(poly, k):
        g = sp.Poly(poly.as_expr(), X, domain=sp.ZZ)
        require(not g.is_zero, ("zero denominator", k))
        for factor in [X+i for i in range(6)] + [d[j] for j in range(2, k)]:
            b = sp.Poly(factor, X, domain=sp.ZZ)
            while not g.rem(b):
                g = g.exquo(b)
        require(g.degree() == 0, ("denominator", k, g))
        check_content(g.LC(), k)

    for k in range(2, 6):
        c.append(c[-1]*(2*k+1)/(2*(m+k)))
        trial_inv = -sum(p[i]*inv[k-i] for i in range(1, k))
        prior = sum(((m+1)*i-k)*q[i+1]*c[k-i]*inv[k-i] for i in range(1, k))/k
        trial_q = (c[k]*trial_inv - prior)/m
        F = equation(second, p, q+[trial_q], k-1)
        Z = equation(third, p, q+[trial_q], k-2)
        A = equation(second, p+[one], q+[trial_q-c[k]/m], k-1) - F
        J = equation(third, p+[one], q+[trial_q-c[k]/m], k-2) - Z
        for value in (F, Z, A, J):
            check_units(value.denom, k)
        if k < 5:
            content, d[k] = sp.primitive(A.numer.as_expr(), X)
            check_content(content, k)
        if k >= 3:
            det = A*Z-J*F
            check_units(det.denom, k)
            S[k] = sp.exquo(det.numer.as_expr(), Y, Y)
            require((sp.degree(S[k], X), sp.degree(S[k], Y)) ==
                    {3: (11, 2), 4: (21, 3), 5: (29, 4)}[k], ("bidegrees", k))
        if k < 5:
            p.append(-F/A)
            inv.append(trial_inv-p[k])
            q.append(trial_q-c[k]*p[k]/m)
    return X, Y, d, S


def certificates():
    x, y, d, S = obstructions()
    T = d[2]*d[3]
    W = (x**2*(x+1)**6*(x+2)**2*(x-1)**5*(x-2)**5
         * (2*x-5)**2*(4*x+5)**2*(2*x+5))
    K = sp.exquo(sp.resultant(S[3], S[4], y), 78732000*W*T**2, x, domain=sp.ZZ)
    require(sp.degree(K, x) == 33 and abs(sp.LC(K, x)) == 467140608, "factor K")

    def dual(f):
        a = sp.Poly(f, x)
        return sum(c*(-5)**i*(2*x)**(a.degree()-i) for (i,), c in a.terms())

    def res(f, g):
        return abs(int(sp.resultant(f, g, x)))

    candidates = (2851, 4093, 367789)
    require(res(T, dual(T)) == 2**33*3**6*5**50*7**3*11**2*2851*4093*367789**2, "singular")
    for p in candidates:
        require(all(p % i for i in range(2, isqrt(p)+1)), ("composite", p))
        for m in range(3, isqrt((p-5)//2)+1):
            if (p-5)//2 % m == 0:
                require(T.subs(x, m) % p != 0, ("singular", p, m))
    R = sp.resultant(S[3], S[5], y)
    require(gcd(res(K, dual(T*K)), res(K, d[4]*R)) ==
            2**1147*3**239*5**1119*7**18*11**4*23**5*29**2*37, "ordinary")
    print("Both integer certificates passed. Candidate primes 23, 29 and 37.")


def orbits(p, U, V):
    m, n = len(U), len(V)
    allowed = [set()] + [{v for v in range(1, p) if pow(1-u*v, p//2, p) == 1}
                         for u in range(1, p)]
    pairs = set()
    for tail in combinations(range(2, p), m-1):
        left = (1, *tail)
        right = set.intersection(*(allowed[u] for u in left))
        for v in combinations(sorted(right), n):
            pairs.add((left, v))
    require((U, V) in pairs, ("representative", p))

    # Lift the shifted product to the projective line. Code infinity by p.
    A = (p, *(pow(u, -1, p) for u in U))
    B = (0, *V)

    def bracket(x, y):
        return 1 if x == p else -1 if y == p else x-y

    images = set()
    for pole, unit in permutations(A, 2):
        for origin in B:
            def chart(z):
                num = bracket(z, origin)*bracket(unit, pole)
                den = bracket(z, pole)*bracket(unit, origin)
                return num*pow(den, -1, p) % p
            left = tuple(sorted(pow(chart(z), -1, p) for z in A if z != pole))
            right = tuple(sorted(chart(z) for z in B if z != origin))
            images.add((left, right))
    require(images == pairs, ("orbits", p))
    print(f"p={p} has {len(pairs)} normalized pairs, all in one orbit.")


if __name__ == "__main__":
    certificates()
    orbits(23, (1, 2, 11), (6, 11, 22))
    orbits(29, (1, 2, 11), (5, 23, 25, 26))
    orbits(37, (1, 2, 7, 18), (4, 13, 17, 27))
