#!/usr/bin/env python3
"""Exact fixtures for the dispersed and concentrated parts of affine amplification."""

import argparse

if __name__ == "__main__":
    argparse.ArgumentParser(description=__doc__, allow_abbrev=False).parse_args()

from collections import Counter
from fractions import Fraction
from itertools import combinations, product

from probe_paley_shift_multiplicities import require


def differences(A, B, p):
    return {(a-b) % p for a in A for b in B}


def energy(A, D, p):
    ratios = Counter(a*pow(d, -1, p) % p for a, d in product(A, D) if a % p)
    return sum(x*x for x in ratios.values())


def mixed(p, P, B):
    D = differences(P, P, p)-{0}
    X = differences(P, differences(P, P, p), p)
    U = differences(P, B, p)
    expanded = {(u+x) % p for u, x in product(U, P)}
    m, n = len(X), len(B)
    q = max(sum((x+t) % p in B for x in X) for t in range(p))
    mixed_energy = mass = sum_d2 = sum_m2 = sum_e = 0
    lines = Fraction(0)
    slope_cost = Fraction(0)
    for c in range(1, p):
        def counts(A):
            return Counter((x-c*y) % p for x, y in product(A, repeat=2))

        rx, rb = counts(X), counts(B)
        M = max(rx.values())
        d = counts(D)[0]
        S = sum(rx[t]*v for t, v in rb.items())
        V = sum(rx[t]*v*v for t, v in rb.items() if v >= 2)
        e = sum(v**3 for v in rb.values() if v >= 2)
        require(S <= m*n*q and V**3 <= n*S*S*M*e, ("intercepts", p, B, c))
        sum_d2 += d*d
        sum_m2 += M*M
        sum_e += e
        mass += d*sum(rx[t]*v*(v-1) for t, v in rb.items())

        a = sum(c*u % p in U for u in U if u)
        mixed_energy += a*d
        if a >= 2:
            rp, full = counts(P), counts(expanded)
            mu = max(rp.values())
            require(len(rp)*mu >= len(P)**2, ("translated lines", p, c))
            require(all(full[t] >= a for t in rp), ("translation", p, c))
            slope_cost += Fraction(a**3, mu)
            lines += sum(v**3 for v in full.values() if v >= 2)
    require(mass**6 <= sum_d2**3*sum_m2*(n*(m*n*q)**2*sum_e)**2, ("slopes", p, B))
    require(mixed_energy == energy(U, D, p), ("energy", p, B))
    require(slope_cost*len(P)**2 <= lines, ("incidence sum", p, B))
    return mass, mixed_energy


def block(p, L, q):
    # Trace of the cube of the Gram matrix versus alternating closed walks.
    Q = {i*i % p for i in range(1, p)}

    def chi(x):
        return (1 if x % p in Q else -1) if x % p else 0

    I = range(L)
    gross = even = walk = 0
    for t in range(p):
        K = [[sum(chi(t+i-q*j)*chi(t+k-q*j) for j in I) for k in I] for i in I]
        gross += sum(K[i][j]*K[j][k]*K[k][i] for i, j, k in product(I, repeat=3))
    for i, a, j, b, k, c in product(I, repeat=6):
        labels = [(x-q*y) % p for x, y in ((i, a), (j, a), (j, b), (k, b), (k, c), (i, c))]
        even += all(v % 2 == 0 for v in Counter(labels).values())
        for t in range(p):
            v = 1
            for x in labels:
                v *= chi(t+x)
            walk += v
    require(walk == gross and even <= 15*L**4, ("walk", p, L, q))


if __name__ == "__main__":
    for prime in (5, 7, 11, 13):
        totals = [mixed(prime, {0, 1, 3}, set(B)) for B in combinations(range(prime), 3)]
        for ratio in range(1, prime):
            block(prime, 3, ratio)
        print(f"p={prime} partners={len(totals)} mass={sum(t[0] for t in totals)} "
              f"energy={sum(t[1] for t in totals)} directions={prime-1}")
