#!/usr/bin/env python3
"""Exact tests for the Fourier packing and two label counts in Paley amplification."""

import argparse

if __name__ == "__main__":
    argparse.ArgumentParser(description=__doc__, allow_abbrev=False).parse_args()

from collections import Counter
from fractions import Fraction
from itertools import combinations, product

from probe_paley_shift_multiplicities import require


def signed(x, p):
    return (x + p // 2) % p - p // 2


def packing(p, m, step):
    # Use the wider band |r| <= p/(3m) to exercise multiple nonzero lifts.
    D = {i * step % p for i in range(1-m, m) if i}
    band = {k for k in range(p) if 3*m*abs(signed(k*step, p)) <= p}
    fibers = Counter()
    spectrum = Counter()
    norm = 0
    for d, k in product(D, band):
        u = d*k % p
        if u:
            j = signed(d*pow(step, -1, p), p)
            r = signed(k*step, p)
            require(j*r == signed(u, p), ("integer lift", p, m, step, d, k))
            fibers[u] += 1
        # Integer Fourier coefficients of different functions at different scales.
        coeff = (d*d+2*d*k+3*k+5) % 19 - 9
        spectrum[u] += coeff
        norm += coeff**2
    # Fourier inversion in the integral group algebra: the total sum over y
    # of e_p((u-v)y) is p for u=v, zero otherwise.
    lhs = sum(x*x for x in spectrum.values())
    M = max(fibers.values(), default=0)
    require(lhs <= spectrum[0]**2 + M*norm, ("packing", p, m, step))
    for u, count in fibers.items():
        a = abs(signed(u, p))
        require(count <= 2*sum(a % j == 0 for j in range(1, m)), ("divisors", p, m, u))
    return M


def visits(p, P, B):
    remaining = set(B)
    pieces = []
    while remaining:
        cell = max((remaining & {(x+t) % p for x in P} for t in range(p)), key=len)
        pieces.append(cell)
        remaining -= cell
    D = {(x-y) % p for x, y in product(P, repeat=2) if x != y}
    X = {(x+d) % p for x, d in product(P, D | {0})}
    copies = [{(b-x)*pow(d, -1, p) % p for b in B} for x, d in product(X, D)]
    mu = Counter(y for C in copies for y in C)
    gamma = Counter(pair for C in copies for pair in product(C, repeat=2))
    require(sum(v*v for v in gamma.values()) <= len(B)*sum(v*v for v in mu.values()),
            ("single-label bound", p, B))
    direct = Counter()
    wd = Counter()
    for C in pieces:
        for b, other in product(C, repeat=2):
            if b == other:
                continue
            d = (b-other) % p
            require(d in D, ("step", d, C))
            w = Fraction(1, len(C))
            wd[d, b] += w
            for x in P:
                direct[(x-b)*pow(d, -1, p) % p] += w
    require(sum(wd.values()) == len(B)-len(pieces), ("endpoint count", p, B))
    require(sum(direct.values()) == len(P)*sum(wd.values()), ("ratio mass", p, B))
    for y in range(p):
        raw = sum((b-d*y) % p in X for b, d in product(B, D))
        require(mu[y] == raw, ("single visits", p, B, y))
        packed = sum(w for (d, b), w in wd.items() if (b+d*y) % p in P)
        require(packed == direct[y], ("pair visits", p, B, y))


if __name__ == "__main__":
    for prime in (5, 7, 11, 13):
        tests = list(combinations(range(prime), 3))
        for partner in tests:
            visits(prime, {0, 1, 2}, partner)
        print(f"p={prime} partners={len(tests)}")
    for prime in (31, 61, 127, 257):
        multiplicities = [packing(prime, m, step) for m in range(2, prime//2+1)
                          for step in (1, 3, prime-2)]
        print(f"p={prime} spectra={len(multiplicities)} max_overlap={max(multiplicities)}")
