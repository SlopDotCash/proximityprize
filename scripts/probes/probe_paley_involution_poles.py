#!/usr/bin/env python3
"""Exact projective involution and signed matrix checks for Paley inversion poles."""

import argparse

if __name__ == "__main__":
    argparse.ArgumentParser(description=__doc__, allow_abbrev=False).parse_args()

from collections import Counter
from itertools import product

from probe_paley_shift_multiplicities import require


def signed_max(M):
    """The unnormalized maximum over independent vertex weights in [-1,1]."""
    return max(sum(abs(sum(s*x for s, x in zip(f, col))) for col in zip(*M))
               for f in product((-1, 1), repeat=len(M)))


def check(p):
    # Use p for the projective point at infinity.
    Q = {x*x % p for x in range(1, p)}

    def sign(t):
        return (1 if t % p in Q else -1) if t % p else 0

    def normal(triple):
        e = pow(next(x for x in triple if x % p), -1, p)
        return tuple(x*e % p for x in triple)

    def act(t, x):
        a, b, d = t
        u, v = (-b, a) if x == p else (-b*x-d, a*x+b)
        require(u % p or v % p, ("singular", t, x))
        return u*pow(v, -1, p) % p if v % p else p

    def value(t, x, y):
        a, b, d = t
        return (a*x*y+b*(x+y)+d) % p

    def table(t, X, Y):
        return tuple(tuple(sign(value(t, x, y)) for y in Y) for x in X)

    classes = {normal((a, b, d)) for a, b, d in product(range(p), repeat=3)
               if (a*d-b*b) % p}
    actions = set()
    for t in classes:
        f = tuple(act(t, x) for x in range(p+1))
        require(all(f[f[x]] == x for x in range(p+1)), ("involution", t))
        require(any(x != f[x] for x in range(p+1)), ("identity", t))
        actions.add(f)
    require(len(actions) == len(classes) == p*p, ("classification", p))

    X = sorted({0, 1, 3, 4, 7} & set(range(p)))
    Y = sorted({1, 2, 3, 5, 8} & set(range(p)))
    checked = 0
    for c in range(p+1):
        hits = Counter()
        # c=p denotes the sum pencil. Every other pencil consists of products
        # at the fixed center c. The excluded zero shift has determinant zero.
        for r in range(p):
            U, V = [x for x in X if x != r], [y for y in Y if y != r]
            S, T = [[pow(x-r, -1, p) for x in Z] for Z in (U, V)]
            for s in range(p):
                A, B, C = (0, 1, -s) if c == p else (1, -c, c*c-s)
                w = (C, B-C*r, A-2*B*r+C*r*r)
                M = table((A, B, C), S, T)
                N = table(w, U, V)
                require(all(N[i][j] == M[i][j]*sign((x-r)*(y-r))
                            for i, x in enumerate(U) for j, y in enumerate(V)),
                        ("signs", p, r, c, s))
                if c != p and not s:
                    require(signed_max(M) == (len(S)-(c in S))*(len(T)-(c in T)),
                            ("zero shift", p, r, c))
                    continue
                t = normal(w)
                require(t in classes, ("pullback", r, c, s))
                a, b, _ = t
                g = value(t, r, r)
                require((g if c == p else a*r+b+c*g) % p == 0, ("recover", r, c, s))
                hits[t] += 1
                if p <= 7:
                    require(signed_max(M) == signed_max(N), ("maximum", r, c, s))
                checked += 1
        require(max(hits.values()) <= 2, ("poles", p, c))
    require(checked == p**3, ("checks", checked))
    print(f"p={p} involutions={len(classes)} pullbacks={checked} rank-one={p*p}")


if __name__ == "__main__":
    for prime in (3, 5, 7, 11, 17, 23):
        check(prime)
