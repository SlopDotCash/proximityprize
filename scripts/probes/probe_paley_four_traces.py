#!/usr/bin/env python3
"""Exact degree-four mixed Paley moment identities, using no curve-point oracle."""

import argparse

if __name__ == "__main__":
    argparse.ArgumentParser(description=__doc__, allow_abbrev=False).parse_args()

from collections import Counter
from fractions import Fraction
from itertools import combinations_with_replacement, product
from math import factorial, prod

from probe_paley_pencil_moments import field_columns
from probe_paley_shift_multiplicities import require


def quartic(p, A):
    """Characters on F_{p^4} by two quadratic norms in a tower."""
    Q = {a*a % p for a in range(1, p)}
    d = next(a for a in range(1, p) if a not in Q)
    pairs = list(product(range(p), repeat=2))

    def norm(u, v):
        return (u*u-d*v*v) % p

    e, f = next((i, j) for i, j in pairs if norm(i, j) and norm(i, j) not in Q)

    def sign(x):
        return (1 if x in Q else -1) if x else 0

    counts = Counter()
    for c, b in pairs:
        # F_{p^2} = F_p[i], i^2=d. Square of the second generator is e+if.
        u, v = c*c+d*b*b, 2*c*b
        h, k = (e*u+d*f*v) % p, (e*v+f*u) % p
        for a, t in pairs:
            counts[tuple(sign(norm((x-a)**2+d*t*t-h, -2*(x-a)*t-k)) for x in A)] += 1
    return counts


def check(p, A, r):
    m, D = len(A), 2*r-2
    d = D-3
    require(d > 0 and p >= 2*r, ("threshold", p, r))
    cols = [Counter(field_columns(p, j, A)) for j in range(1, 4)] + [quartic(p, A)]
    for j, tab in enumerate(cols, 1):
        require(sum(tab.values()) == p**j, ("field", p, j))
        require(all(sum(n*v[i] for v, n in tab.items()) == 0 for i in range(m)),
                ("orthogonality", p, j))

    gram = list(field_columns(p, 1, A)) + [(1,)*m]
    gross = sum(sum(x*y for x, y in zip(u, v))**(2*r) for u, v in product(gram, repeat=2))
    M = m**(2*r)
    # The last column is the projective constant. Compare its row with
    # the off-diagonal Gram moment without taking any floating-point roots.
    diagonal = sum(sum(x*x for x in col)**(2*r) for col in gram)
    rows = [sum(col)**(2*r) for col in gram[:-1]]
    require(sum(rows)**2 + sum(v*v for v in rows) <= (gross-diagonal)*M,
            ("tangent transfer", p, r))
    b = Fraction(1) if r == 3 else Fraction(D*(D-1), 3*D-4)
    cost = 2*(1+b)**2 + D*((D+1)*(1+b*b)+4*b)
    X4 = Y2 = T = 0
    X2 = Y = XZ = X2Y = X2T = X2Y2 = even = count = 0
    for picks in combinations_with_replacement(range(m), 2*r):
        powers = [picks.count(i) for i in range(m)]
        weight = factorial(2*r)//prod(factorial(v) for v in powers)
        s, t, u, v = [1+sum(n*prod(x**a for x, a in zip(col, powers))
                            for col, n in tab.items()) for tab in cols]
        count += 1
        # Weight the first harmonic by X. All terms now clear with p^2.
        gap = (2*(s*s+b*t)**2 -
               D*(s*s*(D*p-t)-2*b*s*(p*s+u)+b*b*(D*p*p-v)))
        if any(a % 2 for a in powers):
            require(gap <= 0, ("dual variance", p, picks, gap))
            # Clear the denominators of (3) by multiplying by p^3.
            lhs = ((2*d*d+2*D*d-D*D)*s*s*p*p + 4*d*s*s*t*p +
                   2*D*d*s*u*p + D*s*s*v + 2*s*s*t*t)
            rhs = D*d*d*(D*p-t)*p*p
            require(lhs <= rhs, ("variance", p, picks, lhs, rhs))
        else:
            require(gap <= cost*p**4, ("exceptional cost", p, picks))
            even += weight
        X4 += weight*s**4
        Y2 += weight*t*t
        T += weight*v
        X2 += weight*s*s
        Y += weight*t
        XZ += weight*s*u
        X2Y += weight*s*s*t
        X2T += weight*s*s*v
        X2Y2 += weight*s*s*t*t
    k = p+1-2*r
    require(X2 == gross, ("Gram", p, r))
    require(Y >= k*M and XZ >= 0 and X2Y >= k*X2, ("mixed", p))
    require(X2T >= (p*p+1-2*r)*X2, ("quartic", p))
    require(X2Y2 >= (k*k+2*p*(p-1))*X2, ("quadratic diagonal", p))
    c = k*k+2*p*(p-1)
    require(Y2 >= c*M and T >= (p*p+1-2*r)*M, ("dual mixed", p))
    lower = max(Fraction(X2**2, M), (6*k-8)*X2-3*p*p*M)
    require(X4 >= lower, ("fourth", p))
    require(2*lower + ((4*b+D)*k+(2*D*b-D*D)*p)*X2 <=
            M*(D*D*p*p-2*c-D*(p*p+1-2*r))*b*b + cost*p**4*even,
            ("dual aggregate", p))
    B = (2*d*d+2*D*d-D*D + 4*d*Fraction(k, p) + D*Fraction(p*p+1-2*r, p*p)
         + 2*Fraction(k*k+2*p*(p-1), p*p))
    require(B*gross <= D*d*d*(D*p-k)*M+12*D*D*p**4*even, ("bound", p))
    print(f"p={p} r={r} grouped={count} tuples={M} even={even} B={B}")


if __name__ == "__main__":
    check(7, [0, 1, 3, 5], 3)
    check(17, [0, 1, 2, 5, 8, 11], 4)
    check(19, [0, 1, 3, 7, 10], 5)
