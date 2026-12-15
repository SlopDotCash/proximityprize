#!/usr/bin/env python3
"""Test the bivariate factorization and signed fibers in exact prime-field arithmetic."""

import argparse

if __name__ == "__main__":
    argparse.ArgumentParser(description=__doc__, allow_abbrev=False).parse_args()

from itertools import combinations
from math import comb, prod

from probe_paley_shift_multiplicities import require


def multiply(p, f, g):
    out = {}
    for (i, j), x in f.items():
        for (k, l), y in g.items():
            q = i+k, j+l
            out[q] = (out.get(q, 0) + x*y) % p
    return {q: x for q, x in out.items() if x}


def combine(p, f, g, sign):
    out = {q: (f.get(q, 0) + sign*g.get(q, 0)) % p for q in f.keys() | g.keys()}
    return {q: x for q, x in out.items() if x}


def divide_diagonal(p, f, m):
    """Long division by (X-Y)^m in F_p[Y][X]."""
    for _ in range(m):
        rest = dict(f)
        result = {}
        for i, j in sorted(rest, reverse=True):
            # Subsequent reductions can create new entries, so finish each chain here.
            while i and (x := rest.get((i, j), 0)):
                result[i-1, j] = (result.get((i-1, j), 0) + x) % p
                del rest[i, j]
                i, j = i-1, j+1
                rest[i, j] = (rest.get((i, j), 0) + x) % p
        require(not any(rest.values()), ("diagonal", p, m))
        f = {q: x for q, x in result.items() if x}
    return f


def alternants(p, sites):
    """Raw product and quotient determinants, using p for the point at infinity."""
    h, d = len(sites)//2, p//2
    S, R = {}, {}

    def wedge(u, v):
        return -1 if v == p else 1 if u == p else u-v

    def minor(T):
        return prod(wedge(v, u) for u, v in combinations(T, 2)) % p

    def poly(T):
        f = [1]
        for u in T:
            if u == p:
                f = [x * (-1)**d % p for x in f]
                continue
            tmp = [0] * (len(f) + d)
            for j in range(d+1):
                c = comb(d, j) * pow(-u, d-j, p)
                for k, x in enumerate(f):
                    tmp[k+j] += x*c
            f = [x % p for x in tmp]
        return [(i, x) for i, x in enumerate(f) if x]

    parts = list(combinations(sites, h))
    polys = {I: poly(I) for I in parts}
    for I in parts:
        J = tuple(u for u in sites if u not in I)
        sign = (-1)**(sum(sites.index(u) for u in I)-h*(h-1)//2)
        c = sign * minor(I) * minor(J) % p
        for i, x in polys[J]:
            for F, T in ((S, J), (R, I)):
                for j, y in polys[T]:
                    F[i, j] = (F.get((i, j), 0) + c*x*y) % p
    return divide_diagonal(p, S, h*(h-1)), divide_diagonal(p, R, h*(h-1))


def fiber(p, F, s, L):
    f = [0] * (L + 1)
    for (i, j), coeff in F.items():
        val = int(j == L) if s == p else pow(s, j, p)
        f[i] = (f[i] + val*coeff) % p
    require(any(f), ("zero fiber", p, s))
    return f


def order(p, f, t):
    if t == p:
        return next(i for i, x in enumerate(reversed(f)) if x)
    for j in range(len(f)):
        if sum(x*comb(i, j)*pow(t, i-j, p) for i, x in enumerate(f) if i >= j) % p:
            return j
    raise ValueError("zero polynomial")


def trial(p, A):
    h = len(A)//2
    k = (p+1)//2 - h
    E = tuple(t for t in range(p+1) if t not in A)
    S, D = alternants(p, E)
    _, DA = alternants(p, A)
    R = divide_diagonal(p, DA, h)
    plus, minus = combine(p, S, D, 1), combine(p, S, D, -1)
    lhs = multiply(p, plus, minus)
    locator = {(0, 0): 1}
    for u in A:
        locator = multiply(p, locator, {(1, 1): 1, (0, 1): -u, (1, 0): -u, (0, 0): u*u})
    if p == 7 and A == (0, 1, 2, 4):
        coeff = plus.get((4, 4), 0)
        require(coeff and plus == {q: x*coeff % p for q, x in locator.items()},
                ("constant positive factor", p, A))
    rhs = multiply(p, multiply(p, R, R), locator)
    require(lhs and lhs.keys() == rhs.keys(), ("support", p, A))
    q = next(iter(lhs))
    require(all((lhs[i]*rhs[q] - rhs[i]*lhs[q]) % p == 0 for i in lhs), ("ratio", p, A))

    def chi(x):
        return (pow(x, p//2, p) + 1) % p - 1

    def bracket(t, s):
        return 1 if t == p else -1 if s == p else t-s

    count = strong = 0
    for s in E:
        f, g = (fiber(p, Z, s, h*k) for Z in (plus, minus))
        total = 0
        for t in range(p+1):
            if t == s:
                continue
            G = sum(chi(bracket(t, u)*bracket(s, u)) for u in A)
            twist = chi(bracket(t, s) * prod(bracket(s, u) for u in A))
            a, b = order(p, f, t), order(p, g, t)
            require(a-b == -twist * G, ("sign", p, A, t, s, a, b, G))
            require(2*(a+b) == G*G + int(t in A), ("mass", p, A, t, s))
            total += a+b
            count += 1
            strong += int(abs(G) >= 4)
        require(total == 2*h*k, ("splitting", p, s))
    return count, strong


def main():
    sources = fibers = strong = 0
    for p in (7, 11, 13, 17):
        for h in range(2, p//2):
            if p > 13 and h < 5:
                continue
            samples = {tuple(range(2*h)), tuple(sorted((2*i) % p for i in range(2*h))),
                       tuple(range(2*h-1)) + (p-1,)}
            if p == 7 and h == 2:
                samples.add((0, 1, 2, 4))
            for A in sorted(samples):
                n, m = trial(p, A)
                fibers += n
                strong += m
                sources += 1
    print(f"Checked {sources} bivariate identities and {fibers} signed pairs, "
          f"including {strong} with absolute Gram entry at least four.")


if __name__ == "__main__":
    main()
