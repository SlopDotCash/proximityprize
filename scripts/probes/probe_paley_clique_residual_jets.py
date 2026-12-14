#!/usr/bin/env python3
"""Exact calculations for paley-clique-residual-jets.md.

uv run --no-project --with sympy python scripts/probes/probe_paley_clique_residual_jets.py
"""

import argparse

if __name__ == "__main__":
    argparse.ArgumentParser(description=__doc__, allow_abbrev=False).parse_args()

from itertools import combinations
from math import comb, isqrt, prod

import sympy as sp


def require(test, label):
    if not test:
        raise ArithmeticError(label)


def power(u, a):
    """First len(u) coefficients of U^a, U(0)=1."""
    f = [sp.Integer(1)]
    for j in range(1, len(u)):
        f.append(sum(((a + 1)*i - j)*u[i]*f[j-i] for i in range(1, j+1))/j)
    return f


def coefficient(n, j, u, v):
    c = sp.rf(sp.S.Half, j)/sp.rf(n, j)
    left = power(u, n-1)
    return sum(v[i]*left[j-i] for i in range(j+1)) - c*power(u, -1)[j]


def symbolic():
    n, m, x, y, z = sp.symbols("n m x y z")
    t = 2*n**2 - 2*n + 1
    r = -t/2
    v = 4*n**4 - 4*n**2 - 3*n + 3
    w = n*(2*n**2 + 1)*t
    f = 4*n**5 - 8*n**4 + 4*n**3 + 2*n**2 + 4*n - 3
    g = 4*n**4 + 8*n**3 - 4*n**2 + n + 3
    h = 8*n**4 - 8*n**3 - 8*n**2 - 4*n + 3
    j4 = (1536*n**13 + 6080*n**12 - 3424*n**11 - 29920*n**10 - 5616*n**9
          + 38736*n**8 + 24192*n**7 - 25928*n**6 - 8636*n**5 + 14164*n**4
          + 7122*n**3 - 6507*n**2 - 2214*n + 1215)
    require(sp.expand(w - v - f) == 0, "simple root")
    k = 2*n/r
    u = [1, k*x/2, (k*(y-x**2) + (k*x)**2 + z)/6]
    e2 = (-f*x**2/(6*(n+1)*t**2) + n*(2*n**2+1)*y/(6*(n+1)*t)
          + (4*n**3-4*n+3)*z/(24*n*(n+1)))
    require(sp.cancel(coefficient(n, 2, u, [1, x, y/2]) - e2) == 0, "global E2")
    scale = n*(2*n-1)*(2*n**2+1)
    expected = {
        2: m*(v*m-w)/(6*(n+1)*t**2),
        3: -scale*g*h/(24*(n+2)*v**3),
        4: scale*j4/(240*(n+2)*(n+3)*v**4),
    }
    for j, target in expected.items():
        series = [sp.ff(k*m, i)/sp.factorial(i+1) for i in range(j+1)]
        residual = [sp.ff(m, i)/sp.factorial(i) for i in range(j+1)]
        value = sp.factor(coefficient(n, j, series, residual))
        if j > 2:
            value = value.subs(m, w/v)
        require(sp.cancel(value-target) == 0, f"pole order {j}")
    for left, right, target in [
        (j4, g, 2**22 * 3**17 * 5 * 13 * 17**2 * 29),
        (j4, h, 2**26 * 3**16 * 5 * 13 * 343307),
        (f, g, 2**6 * 3**7 * 17 * 29),
        (f, h, 2**8 * 3**8),
        (f, 4*n**3 - 4*n + 3, 2**6 * 3**8),
    ]:
        require(abs(sp.resultant(left, right, n)) == target, "resultant")
    require(all(343307 % i for i in range(2, isqrt(343307)+1)), "exception primality")
    require(343307 % 4 == 3, "exception class")


def convolution(a, b, p, length):
    return [sum(a[i]*b[j-i] for i in range(j+1)) % p for j in range(length)]


def local(p, sites):
    """Compute F at each root independently, including its full residual series."""
    n = len(sites)
    d = (p-1)//2
    degree = d+n-1
    wp = {a: prod(a-b for b in sites if a != b) % p for a in sites}
    weights = {a: pow(v, -1, p) for a, v in wp.items()}
    for a in sites:
        series = [(comb(degree, i)*sum(weights[b]*pow(a-b, degree-i, p) for b in sites)
                   - ((-1)**(n-1) if i == 0 else 0)) % p for i in range(degree+1)]
        require(not any(series[:n-1]) and not any(series[d+1:]), "orders")
        require(series[d] and (series[n-1]+comb(degree, n-1)*weights[a]) % p == 0,
                "leading values")
        u = [1]+[0]*(d-1)
        for b in sites:
            if a != b:
                inv = pow(a-b, -1, p)
                u = [1]+[(u[i]+inv*u[i-1]) % p for i in range(1, d)]
        reciprocal = [1]
        for i in range(1, d):
            reciprocal.append(-sum(u[j]*reciprocal[i-j] for j in range(1, i+1)) % p)
        c = 1
        normalized = [entry*pow(series[n-1], -1, p) % p for entry in series[n-1:n-1+d]]
        for j in range(d):
            require(normalized[j] == c*reciprocal[j] % p, "Taylor coefficient")
            if j+1 < d:
                c = c*(2*j+1)*pow(2*(n+j), -1, p) % p
        for _ in range(n-1):
            normalized = convolution(normalized, reciprocal, p, d)
        r = d-n*(n-1)
        require(normalized[r] and not any(normalized[r+1:]), "residual degree")
    return n*d


def finite():
    checks = 0
    for p in (13, 17, 29, 37, 41, 53, 61, 73, 89, 97, 101):
        squares = {i*i % p for i in range(1, p)}
        common = sorted(a for a in squares if (a-1) % p in squares)
        for size in range(1, min(len(common), 4)+1):
            for extra in combinations(common, size):
                if all((a-b) % p in squares for a, b in combinations(extra, 2)):
                    checks += local(p, (0, 1, *extra))
    return checks


if __name__ == "__main__":
    symbolic()
    print("Global E2, three pole formulas, five resultants and exceptional prime verified.")
    print(f"Verified {finite()} local Taylor coefficients on normalized cliques.")
