#!/usr/bin/env python3
"""Exhaustive checks of the one-row reduction on small test domains."""

import argparse

if __name__ == "__main__":
    argparse.ArgumentParser(description=__doc__, allow_abbrev=False).parse_args()

from itertools import combinations, product
from math import prod

from probe_paley_shift_multiplicities import require


def verify(p, U):
    d, u = p//2, len(U)
    squares = {x*x % p for x in range(1, p)}

    def character(v):
        return 0 if v % p == 0 else 1 if v % p in squares else -1

    def centered(v):
        return (v+d) % p-d

    def row(W, x):
        return sum(character(x+y) for y in W)

    require(not U.intersection({-x % p for x in U}), ("opposites", p, U))
    sets = [list(combinations(sorted(U), n)) for n in range(u+1)]
    masses = {T: sum(row(T, x) for x in T) for level in sets for T in level}
    count = 0
    for n in range(1, u+1):
        for sign in (-1, 1):
            L = max(0, max(min(sign*row(W, x) for x in W) for W in sets[n]))
            for T, value in masses.items():
                t = len(T)
                require(n*sign*value <= (L+2)*t*t+n*n*t, ("blocks", T, n))
                if t < n:
                    continue
                W = max(combinations(T, n), key=lambda V: sign*masses[V])
                threshold = min(sign*row(W, x) for x in W) + 2
                for y in set(T)-set(W):
                    require(sign*row(W, y) <= threshold, ("exchange", W, y))
        for W in sets[n]:
            F = [sum(pow(x+y, d, p) for y in W) % p for x in range(p)]
            require(all(centered(F[x]) == row(W, x) for x in range(p)), ("trace", W))
            for m in range(2, d+1):
                L = d//m
                q = [(m*centered(z)-centered(m*z))//p for z in F]
                require(all((q[x] == 0) == (abs(row(W, x)) <= L) for x in range(p)),
                        ("carry", W, m))
                J = [j for j in range(-L, L+1) if (j-n) % 2 == 0]
                resultant = prod((F[x]-j) % p for x in W for j in J) % p
                require((resultant == 0) == any(q[x] == 0 for x in W), ("root", W, m))
                E = sum(v*v for v in q)
                require(p*p*E <= 4*m*m*n*(p-n), ("energy", W, m))
                # The inverse derivative of X^p-X at every node is -1.
                leading = -sum(1-v*v for v in q) % p
                require(leading == E % p, ("leading", W, m))
                count += 1

    for x, y in product(range(p), repeat=2):
        hits = [(a, t) for a in range(1, p) for t in range(p)
                if (a*x+t) % p in U and (a*y-t) % p in U]
        require(len(hits) == (0 if (x+y) % p == 0 else u*u), ("count", x, y))
        total = sum(character(a)*character(a*x+t+a*y-t) for a, t in hits)
        require(total == u*u*character(x+y), ("entry", x, y))
    for X in masses:
        sizes = [sum((a*x+t) % p in U for x in X)
                 for a in range(1, p) for t in range(p)]
        M = len(X)
        require(sum(sizes) == (p-1)*M*u, ("first", X))
        require(sum(s*s for s in sizes) == (p-1)*M*u+M*(M-1)*u*(u-1), ("second", X))
    print(f"p={p} u={u} sets={len(masses)} carries={count} entries={p*p}")


if __name__ == "__main__":
    for prime in (5, 7, 11, 13, 17, 19):
        verify(prime, set(range(1, prime//2+1)))
        Q = {x*x % prime for x in range(1, prime)}
        verify(prime, {x for x in Q if prime-x not in Q or x < prime-x})
