#!/usr/bin/env python3
"""Lane 13 (swarm 2026-12-16): Guruswami-Sudan interpolation as a multi-point Seshadri problem
on the weighted plane P(1,1,e), e = k-1, for received words on mu_n in F_p.

For a received word w: mu_n -> F_p and a multiplicity m, let
    D_m(w) = least (1,e)-weighted degree of a nonzero Q(x,y) with multiplicity >= m at every
             point (x_i, w(x_i))            (Hasse-derivative conditions; exact mod p).
    C_m    = least D whose monomial count exceeds the n*m*(m+1)/2 conditions (counting bound).
A codeword with agreement t > D_m(w)/m is a root of Q, so the interpolant certifies a list at
agreement t exactly when D_m(w) < m*t.  The Johnson agreement is sqrt(n*e), and
C_m/m > sqrt(n*e) for every m (the Guruswami-Sudan wall, `GSJohnsonWall.lean`).  So a
uniform-multiplicity interpolant works at an agreement t <= sqrt(n*e) only if the configuration
is superabundant, D_m(w) < C_m, by enough: n*m/D_m(w) > n/t >= sqrt(n/e).  This script measures
D_m(w) exactly for
  (a) random words (is the configuration on mu_n generic for this purpose?),
  (b) every monomial word x^a, k <= a < n (which lie on the binomial curves y^b = x^(ab mod n) and x^(-ab mod n) y^b = 1),
sweeping p, and reports which words are submaximal (n*m/D_m > sqrt(n/e)) and whether the
submaximal ones are exactly those lying on a curve of weighted degree < sqrt(n*e).
Usage: python3 s16_l13_gs_seshadri.py
"""
import random, sys
from math import comb, isqrt

def is_prime(m):
    if m < 2: return False
    i = 2
    while i * i <= m:
        if m % i == 0: return False
        i += 1
    return True

def elt_of_order(n, p):
    fac = [q for q in range(2, n + 1) if n % q == 0 and is_prime(q)]
    for h in range(2, p):
        g = pow(h, (p - 1) // n, p)
        if all(pow(g, n // q, p) != 1 for q in fac): return g

def rank_mod(rows, p):
    rows = [r[:] for r in rows]; rk = 0
    ncol = len(rows[0])
    for c in range(ncol):
        piv = next((i for i in range(rk, len(rows)) if rows[i][c]), None)
        if piv is None: continue
        rows[rk], rows[piv] = rows[piv], rows[rk]
        inv = pow(rows[rk][c], p - 2, p)
        rows[rk] = [x * inv % p for x in rows[rk]]
        for i in range(len(rows)):
            if i != rk and rows[i][c]:
                f = rows[i][c]
                rows[i] = [(x - f * y) % p for x, y in zip(rows[i], rows[rk])]
        rk += 1
        if rk == len(rows): break
    return rk

def monomials(D, e):
    return [(a, b) for b in range(D // e + 1) for a in range(D - e * b + 1)]

def count_bound(n, e, m):
    D = 0
    while len(monomials(D, e)) <= n * m * (m + 1) // 2: D += 1
    return D

def min_degree(xs, ws, e, m, p, Dmax):
    """least D with a nonzero interpolant of multiplicity >= m at all points"""
    n = len(xs)
    xpow = [[pow(x, j, p) for j in range(Dmax + 1)] for x in xs]
    wpow = [[pow(w, j, p) for j in range(Dmax // e + 2)] for w in ws]
    def has(D):
        mons = monomials(D, e)
        if len(mons) > n * m * (m + 1) // 2: return True        # nullity forced by counting
        # rows = monomials (unknowns), columns = conditions; nullity > 0 iff rank < #monomials
        rows = []
        for (a, b) in mons:
            r = []
            for i in range(n):
                for u in range(m):
                    for v in range(m - u):
                        # Hasse derivative of x^a y^b of order (u,v) at (x_i, w_i)
                        r.append(comb(a, u) * comb(b, v) % p * xpow[i][a - u] % p * wpow[i][b - v] % p
                                 if a >= u and b >= v else 0)
            rows.append(r)
        return rank_mod(rows, p) < len(mons)
    lo, hi = 1, Dmax          # existence is monotone in D and holds at Dmax (counting bound)
    while lo < hi:
        mid = (lo + hi) // 2
        if has(mid): hi = mid
        else: lo = mid + 1
    return lo

def main():
    random.seed(20261216)
    n = 16
    for k in (2, 4, 5):
        e = k - 1
        primes = [17, 97, 113, 193, 1009, 1000033, 2146483681]
        print(f"=== n={n} k={k} e={e}: Johnson agreement sqrt(n e) = {(n*e)**0.5:.3f}, "
              f"generic Seshadri ratio sqrt(n/e) = {(n/e)**0.5:.3f}")
        for m in (1, 2, 3):
            C = count_bound(n, e, m)
            print(f"-- m={m}: counting bound C_m={C} (C_m/m={C/m:.3f}; n m/C_m={n*m/C:.3f})")
            # (a) random words
            for p in primes:
                g = elt_of_order(n, p); xs = [pow(g, i, p) for i in range(n)]
                ds = []
                for _ in range(6 if m < 3 else 3):
                    ws = [random.randrange(p) for _ in range(n)]
                    ds.append(min_degree(xs, ws, e, m, p, C))
                print(f"   random words p={p}: D_m = {ds} (superabundant: {sum(d < C for d in ds)})")
            # (b) monomial words
            for p in (97, 1000033, 2146483681):
                g = elt_of_order(n, p); xs = [pow(g, i, p) for i in range(n)]
                out = []
                for a in range(k, n):
                    ws = [pow(x, a, p) for x in xs]
                    D = min_degree(xs, ws, e, m, p, C)
                    # binomial curves through the word: y^b = x^c (c = a b mod n), weighted degree
                    # max(e b, c), and x^c' y^b = 1 (c' = -a b mod n), weighted degree c' + e b
                    best = min(min(max(e * b, (a * b) % n), (-a * b) % n + e * b)
                               for b in range(1, n + 1))
                    sub = (n * m) ** 2 * e > D * D * n      # n m / D > sqrt(n/e)
                    out.append((a, D, best * m, 'SUB' if sub else '-'))
                print(f"   monomials x^a p={p}: (a, D_m, m*binomial-curve degree, submaximal?) = {out}")
                ok = all((D <= bm) for (_, D, bm, _) in out)
                print(f"   D_m <= m * (binomial curve degree) for all a: {ok}; "
                      f"submaximal words: {[a for (a, D, bm, s) in out if s == 'SUB']}; "
                      f"words with binomial curve degree < sqrt(n e): "
                      f"{[a for (a, D, bm, s) in out if (bm // m) ** 2 < n * e]}")
    return 0

if __name__ == "__main__":
    sys.exit(main())
