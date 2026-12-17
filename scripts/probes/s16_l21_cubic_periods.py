#!/usr/bin/env python3
"""Lane 21: the Gauss periods of mu_{2^30} in F_p, p = 3*2^30 + 1 (index 3: mu_n = cubes).

Gauss (1801): with 4p = L^2 + 27 M^2, L = 1 mod 3, the three cubic periods
eta_0, eta_1, eta_2 (sums of e_p(b x) over x in mu_n, b ranging over the three cosets) are the
roots of  x^3 + x^2 - ((p-1)/3) x - (p (L + 3) - 1)/27 = 0.
Every nonzero frequency b gives one of these three values, so max_{b != 0} |eta_b| is exact.
"""
from math import isqrt, sqrt, log
import cmath

p = 3 * 2**30 + 1
n = 2**30
sol = None
for M in range(1, isqrt(4 * p // 27) + 1):
    r = 4 * p - 27 * M * M
    L = isqrt(r)
    if L * L == r:
        for s in (L, -L):
            if s % 3 == 1:
                sol = (s, M)
        if sol:
            break
L, M = sol
a, b, c = 1.0, -(p - 1) / 3, -(p * (L + 3) - 1) / 27
# depressed cubic roots via numpy-free trig method (three real roots)
A = b - a * a / 3
B = 2 * a**3 / 27 - a * b / 3 + c
rad = 2 * sqrt(-A / 3)
phi = cmath.acos(3 * B / (A * rad)).real / 3
roots = [rad * cmath.cos(phi - 2 * cmath.pi * j / 3).real - a / 3 for j in range(3)]
for x in roots:
    assert abs(x**3 + a * x * x + b * x + c) / p**1.5 < 1e-9
Mx = max(abs(x) for x in roots)
print(f"p = {p} (3*2^30+1), n = 2^30, 4p = L^2 + 27 M^2 with L = {L}, M = {M}")
print("periods:", [round(x, 3) for x in roots], " sum =", round(sum(roots), 6), "(should be -1)")
print(f"max|eta_b| = {Mx:.3f};  classical bound (2 sqrt p + 1)/3 = {(2*sqrt(p)+1)/3:.3f}")
print(f"max|eta_b|/sqrt(n) = {Mx/sqrt(n):.4f};  max/sqrt(2 n ln 3) = {Mx/sqrt(2*n*log(3)):.4f};  "
      f"max^2/(3n) = {Mx*Mx/(3*n):.4f} (<= 1 is the hypothesis of dcEnergyBound_of_normSq_le_three)")


def periods_formula(p):
    for M in range(1, isqrt(4 * p // 27) + 1):
        r = 4 * p - 27 * M * M
        L = isqrt(r)
        if L * L == r:
            s = L if L % 3 == 1 else -L
            if s % 3 == 1:
                L = s
                break
    a, b, c = 1.0, -(p - 1) / 3, -(p * (L + 3) - 1) / 27
    A = b - a * a / 3
    B = 2 * a**3 / 27 - a * b / 3 + c
    rad = 2 * sqrt(-A / 3)
    phi = cmath.acos(max(-1, min(1, 3 * B / (A * rad)))).real / 3
    return sorted(rad * cmath.cos(phi - 2 * cmath.pi * j / 3).real - a / 3 for j in range(3))


def periods_brute(p):
    g = next(g for g in range(2, p) if all(pow(g, (p - 1) // q, p) != 1 for q in (2, 3) if (p - 1) % q == 0))
    H = {pow(g, 3 * i, p) for i in range((p - 1) // 3)}
    out = []
    for b in (1, g, g * g % p):
        out.append(sum(cmath.exp(2j * cmath.pi * (b * x % p) / p) for x in H).real)
    return sorted(out)


print("brute-force check of the period cubic at small primes p = 3*2^k + 1:")
for p in (13, 97, 193, 769, 12289, 786433):
    f, br = periods_formula(p), periods_brute(p)
    print(f"  p={p}: formula {[round(x,4) for x in f]} brute {[round(x,4) for x in br]} "
          f"match={all(abs(x-y) < 1e-6*p for x, y in zip(f, br))}")
