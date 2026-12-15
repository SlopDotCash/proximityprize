#!/usr/bin/env python3
"""Check signed affine chart identities for the one-sided Paley reduction."""

import argparse

if __name__ == "__main__":
    argparse.ArgumentParser(description=__doc__, allow_abbrev=False).parse_args()

from itertools import combinations, product

from probe_paley_shift_multiplicities import require


def check(p):
    Q = {x*x % p for x in range(1, p)}
    chi = [0]+[1 if i in Q else -1 for i in range(1, p)]

    def char(t):
        return chi[t % p]

    def mass(X, Y):
        return sum(char(x+y) for x in X for y in Y)

    full = range(p)
    N = p//4
    U = set(range(1, N+1))
    V = set(range(N+1, 2*N+1))
    count = 0
    for sigma in (1, -1):
        charts = [(a, t) for a in full if char(a) == sigma for t in full]
        # Check the contribution of every single ordered input pair.
        for sign, W in ((1, U), (-1, V)):
            diag = sum(char(2*v) for v in W)
            H = sum(char(v*v-w*w) for v, w in product(W, repeat=2))
            for x, y in product(full, repeat=2):
                total = 0
                for a, t in charts:
                    v, w = (a*x+sign*t) % p, (a*y+sign*t) % p
                    if v in W and w in W:
                        total += char(v+w)
                answer = ((p-1)*diag if x == y else
                          mass(W, W)-diag+sigma*char(x-y)*H)
                require(2*total == answer, ("within", p, W, x, y, sigma))
                count += 1
        for x, y in product(full, repeat=2):
            total = 0
            for a, t in charts:
                v, w = (a*x+t) % p, (a*y-t) % p
                if v in U and w in V:
                    total += char(v+w)
            answer = mass(U, V)+sigma*char(x+y)*N*N if (x+y) % p else 0
            require(2*total == answer, ("cross", p, x, y, sigma))
            count += 1
    print(f"p={p} signed pair identities={count}")


def all_sets(p):
    squares = {x*x % p for x in range(1, p)}

    def chi(v):
        return (1 if v % p in squares else -1) if v % p else 0

    # Every oriented choice of two disjoint, equally sized test sets.
    checked = 0
    for N in range(1, (p-1)//4+1):
        for U in combinations(range(1, p), N):
            for V in combinations(set(range(1, p))-set(U), N):
                if any(-x % p in U+V for x in U+V):
                    continue
                host = U+V
                for n in range(1, 2*N+1):
                    for generic in (True, False):
                        def good(W):
                            sums = {(x+y) % p for x, y in combinations(W, 2)}
                            return not generic or len(sums) == len(W)*(len(W)-1)//2

                        def minimum(W):
                            return min(sum(chi(x+y) for y in W) for x in W)

                        L = max([0]+[minimum(W) for W in combinations(host, n) if good(W)])
                        b = max(sum(not good(W+(z,)) for z in host if z not in W)
                                for j in range(n) for W in combinations(host, j) if good(W))
                        for t in range(2*N+1):
                            for T in combinations(host, t):
                                mass = sum(chi(x+y) for x, y in product(T, repeat=2))
                                require(n*mass <= (L+2)*t*t+n*(n+2*b)*t,
                                        ("deletion", p, U, V, n, T, b, L))
                                checked += 1
    print(f"p={p} principal sums={checked}")


if __name__ == "__main__":
    for prime in (5, 7, 11, 13, 17, 19, 23, 29, 31):
        check(prime)
        if prime <= 11:
            all_sets(prime)
