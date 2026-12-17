#!/usr/bin/env python3
"""Lane 18: checks for the (3,3,3,3) family of `_S16L18DimFourListThree.lean`.

Family (w^2 = -1):  {S U^2, w U^2, -S}, {-U, w S^2 U, U}, {-S U^2, S, w}, {-S U, S U, w U}.

1. sympy: the determinant of the rows (1, e1, e2, e3) equals
   w S^3 U^4 (S^2 - 1)(U - 1)^3 (U + 1) (w^2 + 1)   (exact polynomial identity).
2. On mu_n, n = 16, 32, 64 (w = zeta^(n/4), S = zeta^a, U = zeta^b): number of (a, b) giving
   twelve distinct points, and how many of these configurations are fixed by no map
   x -> zeta^c x^u (u odd, (u, c) != (1, 0)).
3. For those members: whether three of the four cubics are already dependent, and whether the
   four products coincide (common-product class), decided modulo degree-one primes above five
   31-bit primes p = 1 mod n (exact: the 3x3 minors and product differences lie in Z[zeta_n]
   with conjugates of modulus <= 6*3*3*... < 2^8, so a norm divisible by > 2^154 forces 0).
"""
import sympy as sp

S, U, w = sp.symbols('S U w')
# each point as (k, i, j, sign): w^k S^i U^j * (-1)^sign
PTS = [(0, 1, 2, 0), (1, 0, 2, 0), (0, 1, 0, 1),
       (0, 0, 1, 1), (1, 2, 1, 0), (0, 0, 1, 0),
       (0, 1, 2, 1), (0, 1, 0, 0), (1, 0, 0, 0),
       (0, 1, 1, 1), (0, 1, 1, 0), (1, 0, 1, 0)]

def rows_of(vals):
    out = []
    for r in range(4):
        x, y, z = vals[3 * r:3 * r + 3]
        out.append([1, x + y + z, x * y + x * z + y * z, x * y * z])
    return out

sym = [(-1) ** s * w ** k * S ** i * U ** j for (k, i, j, s) in PTS]
d = sp.expand(sp.Matrix(rows_of(sym)).det(method='berkowitz'))
target = sp.expand(w * S**3 * U**4 * (S**2 - 1) * (U - 1)**3 * (U + 1) * (w**2 + 1))
print("1. det - w S^3 U^4 (S^2-1)(U-1)^3(U+1)(w^2+1) =", sp.expand(d - target))

def primes(n, cnt=5):
    out, p = [], 2**31 - (2**31 % n) + 1
    while len(out) < cnt:
        p -= n
        if sp.isprime(p): out.append(p)
    return out

def det3(m, p):
    return (m[0][0] * (m[1][1] * m[2][2] - m[1][2] * m[2][1]) - m[0][1] * (m[1][0] * m[2][2] - m[1][2] * m[2][0])
            + m[0][2] * (m[1][0] * m[2][1] - m[1][1] * m[2][0])) % p

for n in (16, 32, 64):
    PR = primes(n, max(5, 1 + int(5.76 * n / 2 / 30)))
    ZS = []
    for p in PR:
        g = 2
        while True:
            z = pow(g, (p - 1) // n, p)
            if pow(z, n // 2, p) == p - 1: break
            g += 1
        ZS.append([pow(z, t, p) for t in range(n)])
    good = asym = dep = cprod = 0
    for a in range(n):
        for b in range(n):
            E = [((n // 4) * k + a * i + b * j + (n // 2) * s) % n for (k, i, j, s) in PTS]
            if len(set(E)) < 12: continue
            good += 1
            Q = sorted(tuple(sorted(E[3 * r:3 * r + 3])) for r in range(4))
            st = sum(1 for u in range(1, n, 2) for c in range(n)
                     if sorted(tuple(sorted((u * x + c) % n for x in t)) for t in Q) == Q)
            if st == 1: asym += 1
            # dependent triple / common product, exactly via five primes
            isdep = False; same = True
            for p, Z in zip(PR, ZS):
                R4 = rows_of([Z[e] for e in E])
                R4 = [[v % p for v in r] for r in R4]
                prods = [r[3] for r in R4]
                if len(set(prods)) > 1: same = False
            for drop in range(4):
                tri = [r for t, r in enumerate(range(4)) if t != drop]
                allzero = True
                for p, Z in zip(PR, ZS):
                    R4 = [[v % p for v in r] for r in rows_of([Z[e] for e in E])]
                    M = [R4[t] for t in tri]
                    minors = [det3([[row[c] for c in cols] for row in M], p)
                              for cols in ((0, 1, 2), (0, 1, 3), (0, 2, 3), (1, 2, 3))]
                    if any(minors): allzero = False; break
                if allzero: isdep = True
            dep += isdep; cprod += same
    print(f"2./3. n = {n}: members with 12 distinct points {good}; fixed by no x -> zeta^c x^u: {asym}; "
          f"with three dependent cubics: {dep}; with four equal products: {cprod}")
