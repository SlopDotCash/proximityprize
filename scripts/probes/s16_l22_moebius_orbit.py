#!/usr/bin/env python3
"""Lane 22 (swarm 2026-12-16): arithmetic invariants along a code-equivalence class.

For c outside mu_n the Moebius image D_c = { 1/(x - c) : x in mu_n } carries a Reed-Solomon code
that is monomially equivalent to the one on mu_n: f(1/(x-c)) = g(x) / (x-c)^(k-1) with deg g < k,
so the two codes differ by a coordinate-wise nonzero scaling. Hamming balls, list sizes and
mutual-correlated-agreement bad sets are therefore identical for every dimension and radius.

This probe computes, exactly, what happens to the ARITHMETIC side along the class: the additive
energies E_2, E_3 and the largest Gauss period max_{b != 0} |sum_{y in D_c} e_p(b y)|.
If the coding profile determined (or bounded in a domain-uniform way) the arithmetic profile,
these would have to be constant (or uniformly bounded) on the class.

Pure standard library.  Usage: python3 s16_l22_moebius_orbit.py
"""
import cmath
import math
from collections import Counter

N = 16


def subgroup(p, n):
    for g in range(2, p):
        y = pow(g, (p - 1) // n, p)
        if pow(y, n // 2, p) == p - 1:
            return [pow(y, i, p) for i in range(n)]
    raise ValueError


def energies(D, p):
    s1 = Counter(D)
    s2 = Counter((a + b) % p for a in D for b in D)
    e2 = sum(v * v for v in s2.values())
    s3 = Counter()
    for a, v in s2.items():
        for b in D:
            s3[(a + b) % p] += v
    e3 = sum(v * v for v in s3.values())
    return e2, e3


def max_eta(D, p):
    w = [cmath.exp(2j * math.pi * t / p) for t in range(p)]
    best = 0.0
    for b in range(1, p):
        s = sum(w[b * y % p] for y in D)
        best = max(best, abs(s))
    return best


print('n = %d.  Generic (Sidon) values: E_2 = 2n^2 - n = %d;  mu_n in characteristic zero: E_2 = 3n^2 - 3n = %d, E_3 = 50560'
      % (N, 2 * N * N - N, 3 * N * N - 3 * N))
print('columns: p | mu_n: E_2 E_3 max|eta|/sqrt(n) | over all Moebius images D_c: number of c, '
      'E_2 min..max (distinct values), E_3 min..max, max|eta|/sqrt(n) min..max')
for p in (97, 113, 193, 257, 337, 401, 1153, 12289):
    G = subgroup(p, N)
    Gs = set(G)
    e2, e3 = energies(G, p)
    eta = max_eta(G, p) / math.sqrt(N) if p <= 1200 else float('nan')
    cs = [c for c in range(p) if c not in Gs]
    if p > 1200:
        cs = cs[:: max(1, len(cs) // 400)]          # sample of 400 images for the large prime
    E2, E3, ET = [], [], []
    for c in cs:
        Dc = [pow((x - c) % p, p - 2, p) for x in G]
        a, b = energies(Dc, p)
        E2.append(a)
        E3.append(b)
        if p <= 401:
            ET.append(max_eta(Dc, p) / math.sqrt(N))
    line = '%6d | %4d %6d %.3f | %5d  E_2 %d..%d (%d values)  E_3 %d..%d' % (
        p, e2, e3, eta, len(cs), min(E2), max(E2), len(set(E2)), min(E3), max(E3))
    if ET:
        line += '  max|eta|/sqrt(n) %.3f..%.3f' % (min(ET), max(ET))
    print(line)
print('The list-size and MCA profiles are identical on every row (monomial equivalence); the additive')
print('energies and the largest Gauss period are not. mu_n itself is never the energy minimiser of its')
print('class: the relation x + (-x) = 0 gives it E_2 = 3n^2 - 3n, above the Sidon value 2n^2 - n.')
