#!/usr/bin/env python3
"""Lane 13 (swarm 2026-12-16): numerical companion to
ArkLib/Research/ProximityGap/Frontier/_S16L13PullbackSyzygyGap.lean.

For pairwise disjoint subsets A, B, C of mu_N in F_p (as exponent sets of a fixed element of
order N) let delta1(A,B,C) be the least product degree of a nonzero syzygy of (W_A, W_B, W_C).
The pullback of S under x -> x^m is {x in mu_{mN} : x^m in S}.  The Lean theorem
`minSyz_expand` says delta1(pullback) = m * delta1.  This script
  1. checks that law on random triples for several (N, m, sizes, p), sweeping p;
  2. exhibits the middle-band occupant of `middle_band_occupied_of_independent_cubics`
     on mu_64 (d = 12, delta1 = 16, gap 4) and dyadic analogues on mu_{2^j};
  3. confirms the Kudo-Yokoyama reading: the Hilbert function of F_p[x,z]/(W_A,W_B,W_C)^hom in
     degree D is (D+1) - rank(Syl_D), and it differs from the generic value exactly when
     delta1 is below the generic floor(S/2) (S = a+b+c).
Everything is exact arithmetic mod p.  Usage: python3 s16_l13_pullback_check.py
"""
import random, sys

def is_prime(m):
    if m < 2: return False
    i = 2
    while i * i <= m:
        if m % i == 0: return False
        i += 1
    return True

def prime_factors(n):
    out, q = [], 2
    while q * q <= n:
        if n % q == 0:
            out.append(q)
            while n % q == 0: n //= q
        q += 1
    if n > 1: out.append(n)
    return out

def elt_of_order(n, p):
    for h in range(2, p):
        g = pow(h, (p - 1) // n, p)
        if all(pow(g, n // q, p) != 1 for q in prime_factors(n)):
            return g
    raise ValueError

def wpoly(exps, g, p):
    w = [1]
    for e in exps:
        r = pow(g, e, p)
        nw = [0] * (len(w) + 1)
        for i, c in enumerate(w):
            nw[i + 1] = (nw[i + 1] + c) % p
            nw[i] = (nw[i] - r * c) % p
        w = nw
    return w

def rank_mod(rows, p):
    rows = [r[:] for r in rows]
    rk, ncol = 0, len(rows[0]) if rows else 0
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
    return rk

def syl_rows(ws, D):
    """shifts X^i W (deg X^i W <= D) as vectors of length D+1"""
    rows = []
    for w in ws:
        d = len(w) - 1
        for i in range(D - d + 1):
            rows.append([0] * i + w + [0] * (D - d - i))
    return rows

def delta1(ws, p):
    S = sum(len(w) - 1 for w in ws)
    D = max(len(w) - 1 for w in ws)
    while True:
        rows = syl_rows(ws, D)
        if rank_mod(rows, p) < len(rows): return D
        D += 1
        if D > S: raise RuntimeError

def pull(S, N, m):
    return sorted(j for j in range(N * m) if (j % N) in S)

def main():
    random.seed(20261216)
    ok = True
    print("== 1. pullback law delta1(pullback) = m * delta1, random triples, p-sweep ==")
    for (N, m, sizes) in [(16, 2, (3, 3, 3)), (16, 4, (3, 3, 3)), (16, 2, (4, 4, 4)), (16, 4, (4, 5, 3)),
                          (12, 3, (3, 3, 3)), (12, 5, (2, 3, 4)), (32, 2, (5, 5, 5)), (9, 4, (3, 3, 3))]:
        n = N * m
        primes = [q for q in range(n + 1, 60 * n, n) if is_prime(q)][:4]
        big = next(q for q in range((10**9 // n) * n + 1, 10**9 + 10**6, n) if is_prime(q))
        for p in primes + [big]:
            g = elt_of_order(n, p); gN = pow(g, m, p)
            bad = 0; hist = {}
            for _ in range(40):
                perm = random.sample(range(N), sum(sizes))
                A, B, C = perm[:sizes[0]], perm[sizes[0]:sizes[0] + sizes[1]], perm[sizes[0] + sizes[1]:]
                d1 = delta1([wpoly(S, gN, p) for S in (A, B, C)], p)
                d1p = delta1([wpoly(pull(set(S), N, m), g, p) for S in (A, B, C)], p)
                hist[(d1, d1p)] = hist.get((d1, d1p), 0) + 1
                if d1p != m * d1: bad += 1
            ok &= (bad == 0)
            print(f"N={N} m={m} sizes={sizes} p={p}: 40 triples, violations={bad}, (delta1,delta1_pullback) hist={sorted(hist.items())}")
    print("== 2. middle-band occupants from independent cubics on mu_16, pulled back by X^(2^j) ==")
    A, B, C = [0, 1, 2], [3, 4, 5], [6, 7, 8]
    for m in (1, 2, 4, 8, 16):
        n = 16 * m
        for p in [q for q in range(n + 1, 400 * n, n) if is_prime(q)][:3] + \
                 [next(q for q in range((2**31 // n - 2000) * n + 1, 2**31, n) if is_prime(q))]:
            g = elt_of_order(n, p)
            ws = [wpoly(pull(set(S), 16, m), g, p) for S in (A, B, C)]
            d1 = delta1(ws, p); d = 3 * m; S = 9 * m
            mid = (d < d1 <= S // 2 - 2)
            print(f"n={n} d={d} p={p}: delta1={d1} delta2={S-d1} gap={S-2*d1} iota={(S-2*d1)//2} "
                  f"middleBand({d},{d},{d},{d1})={mid} expected delta1={4*m}")
            ok &= (d1 == 4 * m)
    print("== 3. Kudo-Yokoyama reading: Hilbert function HF(D) = D+1-rank(Syl_D) vs generic ==")
    # generic value for three forms of degree d in two variables (Froberg, n=2):
    # HF_gen(D) = max(0, (D+1) - 3*(D-d+1)) for D >= d, D+1 for D < d  (until it hits 0)
    for (n, d, sets) in [(16, 4, ([0, 4, 8, 12], [1, 5, 9, 13], [2, 6, 10, 14])),      # cosets: floor
                         (16, 4, ([0, 1, 2, 3], [4, 5, 6, 7], [8, 9, 10, 11])),        # generic-looking
                         (32, 6, (pull({0, 1, 2}, 16, 2), pull({3, 4, 5}, 16, 2), pull({6, 7, 8}, 16, 2)))]:
        p = next(q for q in range((10**9 // n) * n + 1, 10**9 + 10**6, n) if is_prime(q))
        g = elt_of_order(n, p)
        ws = [wpoly(S, g, p) for S in sets]
        d1 = delta1(ws, p)
        hf, hfgen = [], []
        for D in range(d, 3 * d - 1):
            rows = syl_rows(ws, D)
            hf.append(D + 1 - rank_mod(rows, p))
            hfgen.append(max(0, (D + 1) - 3 * (D - d + 1)))
        print(f"n={n} d={d} p={p} delta1={d1} generic delta1={3*d//2}: HF(D), D={d}..{3*d-2}: {hf} generic: {hfgen} "
              f"equal={hf == hfgen}")
        ok &= ((hf == hfgen) == (d1 == 3 * d // 2))
    print("ALL CHECKS PASS" if ok else "SOME CHECK FAILED")
    return 0 if ok else 1

if __name__ == "__main__":
    sys.exit(main())
