#!/usr/bin/env python3
"""All primes at once: every degree-1 prime at which a triple of d-subsets of mu_n is an accidental
three-full-fibre pencil, by characteristic-0 norms (exact integers).

For disjoint d-subsets A, B, C of Z/n (exponents of zeta = zeta_n) and x, y outside A u B put
    delta(x, y) = Z_B(zeta^x) Z_A(zeta^y) - Z_B(zeta^y) Z_A(zeta^x)   in Z[zeta].
For a prime P | p of Z[zeta] with p odd, the triple is a pencil modulo P iff Z_B/Z_A is constant
on C modulo P (Z_A(zeta^c) is a product of differences of n-th roots of unity, a unit away from 2),
iff P divides delta(c1, c) for all c in C.  Hence p divides
    G(T) = gcd_{c in C \\ c1} N(delta(c1, c)),     N = norm from Q(zeta) to Q.
If G(T) = 0 then delta(c1, c) = 0 for all c, i.e. T is a characteristic-0 pencil.
Every prime factor p = 1 mod n of a nonzero G(T) is then tested directly in F_p at all n/2
primitive n-th roots of unity g (the n/2 degree-1 primes above p).

Completeness: the affine maps x -> u x + s (u odd) act on triples compatibly with the Galois
action and preserve the rational prime below P, so A runs over affine-orbit representatives of
d-subsets and B, C over all disjoint pairs of d-subsets of the complement.

Usage: allprimes.py n d [procs]
Output: one line per accidental (canonical triple, p, number of g) and a summary of all primes.
"""
import os
import sys
from itertools import combinations
from math import gcd
from multiprocessing import Pool

import flint

N = D = H = 0
PHI = None
DIFF = None


def setup(n, d):
    """Z[zeta_n] = Z[x]/(x^H + 1) with flint integer polynomials; DIFF[x][s] = zeta^x - zeta^s."""
    global N, D, H, PHI, DIFF
    N, D, H = n, d, n // 2
    x = flint.fmpz_poly([0, 1])
    PHI = x ** H + 1

    def rt(e):
        e %= n
        return x ** e if e < H else -(x ** (e - H))
    DIFF = [[(rt(a) - rt(b)) % PHI for b in range(n)] for a in range(n)]


def norm(a):
    """|N_{Q(zeta)/Q}(a)| = |Res(x^H + 1, a)|."""
    if a.is_zero():
        return 0
    return abs(int(PHI.resultant(a)))


def affine_reps(n, d):
    reps = []
    seen = set()
    for S in combinations(range(n), d):
        if S in seen:
            continue
        orb = set()
        for u in range(1, n, 2):
            for s in range(n):
                orb.add(tuple(sorted((u * x + s) % n for x in S)))
        seen |= orb
        reps.append(min(orb))
    return reps


def small_strip(G, n):
    """Remove prime factors not = 1 mod n (trial division up to 10^4), return the rest."""
    for q in range(2, 10000):
        if G % q == 0 and (q % n != 1):
            while G % q == 0:
                G //= q
    return G


def work(args):
    A, = args
    n, d = N, D
    rest = [x for x in range(n) if x not in A]
    out = []
    for B in combinations(rest, d):
        Bs = set(B)
        comp = [x for x in rest if x not in Bs]
        ZA, ZB = {}, {}
        for x in comp:
            za = flint.fmpz_poly([1])
            for a in A:
                za = (za * DIFF[x][a]) % PHI
            zb = flint.fmpz_poly([1])
            for b in B:
                zb = (zb * DIFF[x][b]) % PHI
            ZA[x], ZB[x] = za, zb
        Nd = {}
        for x, y in combinations(comp, 2):
            Nd[(x, y)] = norm((ZB[x] * ZA[y] - ZB[y] * ZA[x]) % PHI)
        for C in combinations(comp, d):
            if C[0] < B[0]:
                continue  # unordered {B, C}: require min B < min C
            c1 = C[0]
            G = 0
            for c in C[1:]:
                G = gcd(G, Nd[(c1, c)])
                if G == 1:
                    break
            if G == 1:
                continue
            if G == 0:
                continue  # characteristic-0 pencil
            for c, c2 in combinations(C[1:], 2):
                G = gcd(G, Nd[(c, c2)])
            G = small_strip(G, n)
            if G > 1:
                out.append((A, B, C, G))
    return out


def fp_test(n, p, g, A, B, C):
    def Z(S, X):
        r = 1
        for s in S:
            r = r * (X - pow(g, s, p)) % p
        return r
    vals = set()
    for c in C:
        X = pow(g, c, p)
        vals.add(Z(B, X) * pow(Z(A, X), p - 2, p) % p)
        if len(vals) > 1:
            return False
    return True


def canon(T, n):
    best = None
    for s in range(n):
        for sign in (1, -1):
            img = tuple(sorted(tuple(sorted((sign * x + s) % n for x in S)) for S in T))
            if best is None or img < best:
                best = img
    return best


def main():
    if len(sys.argv) < 3 or sys.argv[1] in ("-h", "--help"):
        sys.exit(__doc__)
    n, d =int(sys.argv[1]), int(sys.argv[2])
    procs = int(sys.argv[3]) if len(sys.argv) > 3 else 16
    setup(n, d)
    reps = affine_reps(n, d)
    print("# n=%d d=%d affine reps of A: %d" % (n, d, len(reps)), flush=True)
    with Pool(procs, initializer=setup, initargs=(n, d)) as pool:
        res = pool.map(work, [(A,) for A in reps], chunksize=1)
    cands = [r for part in res for r in part]
    print("# candidates with G > 1 after stripping: %d" % len(cands), flush=True)
    hits = {}
    for A, B, C, G in cands:
        for p, _e in flint.fmpz(G).factor():
            p = int(p)
            if p % n != 1:
                continue
            gs = []
            # all primitive n-th roots of unity mod p
            for a in range(2, p):
                z = pow(a, (p - 1) // n, p)
                if pow(z, n // 2, p) != 1:
                    break
            for u in range(1, n, 2):
                g = pow(z, u, p)
                if fp_test(n, p, g, A, B, C):
                    gs.append(g)
            if gs:
                key = (canon((A, B, C), n), p)
                hits[key] = len(gs)
    primes = {}
    for (T, p), k in sorted(hits.items(), key=lambda t: (t[0][1], t[0][0])):
        print("ACC p=%d ng=%d T=%s" % (p, k, T))
        primes[p] = primes.get(p, 0) + 1
    print("# primes with an accident (p: dihedral classes met through an affine rep):")
    print("# " + " ".join("%d:%d" % kv for kv in sorted(primes.items())))
    print("# largest accident prime: %s" % (max(primes) if primes else None))


if __name__ == "__main__":
    main()
