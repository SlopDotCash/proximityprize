#!/usr/bin/env python3
"""Lane 13 (swarm 2026-12-16): why the degeneration step of the elementary Nagata proof
(arXiv 2612.18883, Props. 2.2 and 2.4) does not transfer to received-word configurations.

The proof bounds interpolants at GENERIC points from above by specializing to a collinear
configuration, where the conditions become univariate divisibilities P(x)^(m-a) | Q_a(x).
For a received word w on a domain {x_i} the only structure-preserving one-parameter family is
w_s = s*w (the torus action y -> s*y, which fixes every monomial-spanned space).  All s != 0 are
equivalent, and s = 0 is the collinear configuration (x_i, 0).  By lower semicontinuity of rank,

    dim { Q in span(E) : mult >= m at all (x_i, w_i) }  <=  dim { same at all (x_i, 0) }

for every set E of monomials x^a y^b, every word w and every multiplicity m.  So the collinear
(codeword) configuration is the WORST case, and the transferred bound is the trivial one:
for the weighted triangle E = {a + e b <= D},
    dim at the zero word = sum_{b <= D/e} max(0, D - e b - n*max(m - b, 0) + 1).
This script checks both statements exactly (mod p, sweeping p): the closed form at the zero
word, and the inequality for random and monomial words on weighted triangles and on random
monomial sets.  Usage: python3 s16_l13_codeword_extremality.py
"""
import random, sys
from math import comb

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
    for c in range(len(rows[0])):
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

def nullity(mons, xs, ws, m, p):
    rows = []
    for (a, b) in mons:
        r = []
        for x, w in zip(xs, ws):
            for u in range(m):
                for v in range(m - u):
                    r.append(comb(a, u) * comb(b, v) % p * pow(x, a - u, p) % p * pow(w, b - v, p) % p
                             if a >= u and b >= v else 0)
        rows.append(r)
    return len(mons) - rank_mod(rows, p)

def main():
    random.seed(20261216)
    n = 16; ok = True; checks = 0
    for p in (17, 97, 193, 1009, 1000033, 2146483681):
        g = elt_of_order(n, p); xs = [pow(g, i, p) for i in range(n)]
        zero = [0] * n
        worst = 0
        for e in (1, 3):
            for m in (1, 2, 3):
                for D in range(2, 26, 3):
                    mons = [(a, b) for b in range(D // e + 1) for a in range(D - e * b + 1)]
                    closed = sum(max(0, D - e * b - n * max(m - b, 0) + 1) for b in range(D // e + 1))
                    z = nullity(mons, xs, zero, m, p)
                    ok &= (z == closed); checks += 1
                    words = [[random.randrange(p) for _ in range(n)] for _ in range(2)]
                    words.append([pow(x, 7, p) for x in xs])
                    words.append([(x * x + 3) % p if i < 9 else random.randrange(p) for i, x in enumerate(xs)])
                    for w in words:
                        v = nullity(mons, xs, w, m, p)
                        ok &= (v <= z); checks += 1; worst = max(worst, v - z)
        for _ in range(30):                      # random monomial sets (torus invariant spaces)
            m = random.choice((1, 2, 3))
            mons = random.sample([(a, b) for a in range(40) for b in range(8)], random.randrange(20, 110))
            z = nullity(mons, xs, zero, m, p)
            w = [random.randrange(p) for _ in range(n)]
            v = nullity(mons, xs, w, m, p)
            ok &= (v <= z); checks += 1; worst = max(worst, v - z)
        print(f"p={p}: checks so far {checks}, max (dim at w) - (dim at zero word) = {worst}, all ok = {ok}")
    print("ALL CHECKS PASS" if ok else "SOME CHECK FAILED")
    return 0 if ok else 1

if __name__ == "__main__":
    sys.exit(main())
