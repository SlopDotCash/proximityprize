#!/usr/bin/env python3
"""All primes at once for reflection-symmetric triples on mu_n (characteristic-0 norms, exact).

Strata (sigma_s(x) = s - x on exponents, s in {0, 1}; every reflection is conjugate to one of these
by a rotation):
  swap<s> : sigma_s(A) = A and sigma_s(B) = C   (a reflection exchanging two fibres)
  fix<s>  : sigma_s fixes A, B and C
  swapr   : the half-turn x -> x + n/2 fixes A and exchanges B, C  (a half-turn fixing all three
            fibres makes T an x^2-pullback, which is not a separate stratum)
For each triple, R = Z_C/Z_B must be constant on A modulo P.  With
delta(a0, a) = Z_C(z^a0) Z_B(z^a) - Z_C(z^a) Z_B(z^a0) in Z[zeta], a prime P | p (p odd) makes T a
pencil iff P | delta(a0, a) for all a in A, so p | G(T) = gcd_a N(delta(a0, a)).  G = 0 means a
characteristic-0 pencil.  Prime factors p = 1 mod n of G are tested in F_p at all n/2 primitive
n-th roots of unity.  A runs over orbits of the affine maps x -> u x + t that commute with sigma_s;
B over all admissible sets (unordered {B, C} for swap strata).

Usage: sym_allprimes.py n d stratum [procs]
"""
import sys
from itertools import combinations, product
from math import gcd
from multiprocessing import Pool

import flint

N = D = H = 0
PHI = None
DIFF = None
STRAT = None


def setup(n, d, strat):
    global N, D, H, PHI, DIFF, STRAT
    N, D, H, STRAT = n, d, n // 2, strat
    x = flint.fmpz_poly([0, 1])
    PHI = x ** H + 1

    def root(e):
        e %= n
        return x ** e if e < H else -(x ** (e - H))
    DIFF = [[(root(a) - root(b)) % PHI for b in range(n)] for a in range(n)]


def Zval(a, S):
    r = flint.fmpz_poly([1])
    for s in S:
        r = (r * DIFF[a][s]) % PHI
    return r


def norm(e):
    if e.is_zero():
        return 0
    return abs(int(PHI.resultant(e)))


def strip(G, n):
    for q in range(2, 10000):
        if G % q == 0 and q % n != 1:
            while G % q == 0:
                G //= q
    return G


def invol(s, x, n):
    """The involution of the stratum: x -> s - x (s = 0, 1) or the half-turn x -> x + n/2 (s = 'r')."""
    return (x + n // 2) % n if s == "r" else (s - x) % n


def stratum_s(strat):
    return strat[-1] == "r" and "r" or int(strat[-1])


def pairs_of(s, n):
    fixed = [x for x in range(n) if invol(s, x, n) == x]
    prs = sorted({tuple(sorted((x, invol(s, x, n)))) for x in range(n) if invol(s, x, n) != x})
    return fixed, prs


def group(s, n):
    """Affine maps x -> u x + t (u odd) commuting with the involution."""
    G = []
    for u in range(1, n, 2):
        for t in range(n):
            if s == "r" or (2 * t - s * (1 - u)) % n == 0:
                G.append((u, t))
    return G


def invariant_sets(s, n, d, avoid=()):
    fixed, prs = pairs_of(s, n)
    fixed = [f for f in fixed if f not in avoid]
    prs = [pr for pr in prs if pr[0] not in avoid and pr[1] not in avoid]
    out = []
    for k in range(len(fixed) + 1):
        if (d - k) % 2 or d - k < 0:
            continue
        for F in combinations(fixed, k):
            for P in combinations(prs, (d - k) // 2):
                out.append(tuple(sorted(list(F) + [x for pr in P for x in pr])))
    return out


def A_reps(s, n, d):
    grp = group(s, n)
    seen, reps = set(), []
    for A in invariant_sets(s, n, d):
        if A in seen:
            continue
        orb = {tuple(sorted((u * x + t) % n for x in A)) for u, t in grp}
        seen |= orb
        reps.append(A)
    return reps


def triples_for_A(A):
    n, d, strat = N, D, STRAT
    s = stratum_s(strat)
    Aset = set(A)
    if strat.startswith("swap"):
        fixed, prs = pairs_of(s, n)
        prs = [pr for pr in prs if pr[0] not in Aset]
        for P in combinations(prs, d):
            for pick in product((0, 1), repeat=d):
                B = tuple(sorted(pr[i] for pr, i in zip(P, pick)))
                C = tuple(sorted(invol(s, b, n) for b in B))
                if B < C:
                    yield A, B, C
    else:
        rest = invariant_sets(s, n, d, avoid=Aset)
        for B in rest:
            Bs = set(B)
            for C in rest:
                if B < C and not (Bs & set(C)):
                    yield A, B, C


def work(A):
    out = []
    cnt = 0
    for A_, B, C in triples_for_A(A):
        cnt += 1
        a0 = A_[0]
        zc0, zb0 = Zval(a0, C), Zval(a0, B)
        G = 0
        char0 = True
        for a in A_[1:]:
            dl = (zc0 * Zval(a, B) - Zval(a, C) * zb0) % PHI
            if dl.is_zero():
                continue
            char0 = False
            G = gcd(G, norm(dl))
            if G == 1:
                break
        if char0 or G == 1:
            continue
        G = strip(G, N)
        if G > 1:
            out.append((A_, B, C, G))
    return cnt, out


def fp_test(n, p, g, A, B, C):
    def Z(S, X):
        r = 1
        for s in S:
            r = r * (X - pow(g, s, p)) % p
        return r
    vals = set()
    for a in A:
        X = pow(g, a, p)
        vals.add(Z(C, X) * pow(Z(B, X), p - 2, p) % p)
        if len(vals) > 1:
            return False
    return True


def main():
    if len(sys.argv) < 4 or sys.argv[1] in ("-h", "--help"):
        sys.exit(__doc__)
    n, d, strat = int(sys.argv[1]), int(sys.argv[2]), sys.argv[3]
    procs = int(sys.argv[4]) if len(sys.argv) > 4 else 16
    s = stratum_s(strat)
    setup(n, d, strat)
    reps = A_reps(s, n, d)
    print("# n=%d d=%d stratum=%s A-orbit reps: %d" % (n, d, strat, len(reps)), flush=True)
    with Pool(procs, initializer=setup, initargs=(n, d, strat)) as pool:
        res = pool.map(work, reps, chunksize=1)
    total = sum(c for c, _ in res)
    cands = [r for _, part in res for r in part]
    print("# triples examined: %d; candidates: %d" % (total, len(cands)), flush=True)
    hits = {}
    for A, B, C, G in cands:
        for p, _e in flint.fmpz(G).factor():
            p = int(p)
            if p % n != 1:
                continue
            for a in range(2, p):
                z = pow(a, (p - 1) // n, p)
                if pow(z, n // 2, p) != 1:
                    break
            ng = sum(1 for u in range(1, n, 2) if fp_test(n, p, pow(z, u, p), A, B, C))
            if ng:
                hits.setdefault(p, []).append(((A, B, C), ng))
    for p in sorted(hits):
        for T, ng in hits[p]:
            print("ACC p=%d ng=%d T=%s" % (p, ng, T))
    print("# primes: " + " ".join("%d:%d" % (p, len(v)) for p, v in sorted(hits.items())))
    print("# largest accident prime in stratum: %s" % (max(hits) if hits else None))


if __name__ == "__main__":
    main()
