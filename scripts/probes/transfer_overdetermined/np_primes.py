#!/usr/bin/env python3
"""Accident primes of the defect-1 stratum, over all primes, from nearpencil.c output.

A defect-1 near-pencil (B, C, A') has R = Z_C/Z_B constant on A' (|A'| = d - 1) in
characteristic 0.  For each x outside B u C u A', the triple (A' + x, B, C) is a pencil modulo a
degree-1 prime P | p iff P divides delta = Z_C(z^x) Z_B(z^a0) - Z_C(z^a0) Z_B(z^x) (a0 in A'),
so p | N(delta): one condition, and the primes are the factors of a single norm.  Every factor
p = 1 mod n is verified directly in F_p at all n/2 primitive n-th roots of unity.
For defect K > 1 the K extra points X give the condition P | delta(x) for all x in X, so
p | gcd of the K norms.
Also prints the number of near-pencils by tag (P = characteristic-0 pencil, N<k> = defect k).
Usage: np_primes.py n d FILE [procs] [K]      (K = defect, default 1)
"""
import sys
from collections import Counter
from itertools import combinations
from math import gcd
from multiprocessing import Pool

import flint

N = H = 0
PHI = DIFF = None


def setup(n):
    global N, H, PHI, DIFF
    N, H = n, n // 2
    x = flint.fmpz_poly([0, 1])
    PHI = x ** H + 1

    def rt(e):
        e %= n
        return x ** e if e < H else -(x ** (e - H))
    DIFF = [[(rt(a) - rt(b)) % PHI for b in range(n)] for a in range(n)]


def Zval(a, S):
    r = flint.fmpz_poly([1])
    for s in S:
        r = (r * DIFF[a][s]) % PHI
    return r


def bits(m, n):
    return tuple(i for i in range(n) if (m >> i) & 1)


def affine_canon(T, n):
    best = None
    for u in range(1, n, 2):
        for t in range(n):
            img = tuple(sorted(tuple(sorted((u * x + t) % n for x in S)) for S in T))
            if best is None or img < best:
                best = img
    return best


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


def strip(G, n):
    for q in range(2, 10000):
        if G % q == 0 and q % n != 1:
            while G % q == 0:
                G //= q
    return G


def job(args):
    Ap, B, C, k = args
    n = N
    a0 = Ap[0]
    zc0, zb0 = Zval(a0, C), Zval(a0, B)
    used = set(Ap) | set(B) | set(C)
    nx = {}
    for x in range(n):
        if x in used:
            continue
        dl = (Zval(x, C) * zb0 - zc0 * Zval(x, B)) % PHI
        if dl.is_zero():
            continue  # x is in the class; the class is maximal, so this does not happen
        nx[x] = abs(int(PHI.resultant(dl)))
    out = []
    for X in combinations(sorted(nx), k):
        G = 0
        for x in X:
            G = gcd(G, nx[x])
        G = strip(G, n)
        if G == 1:
            continue
        A = tuple(sorted(Ap + X))
        for p, _e in flint.fmpz(G).factor():
            p = int(p)
            if p % n != 1:
                continue
            z = next(pow(a, (p - 1) // n, p) for a in range(2, p) if pow(pow(a, (p - 1) // n, p), n // 2, p) != 1)
            ng = sum(1 for u in range(1, n, 2) if fp_test(n, p, pow(z, u, p), A, B, C))
            if ng:
                out.append((p, (A, B, C), ng, G.bit_length()))
    return out


def main():
    if len(sys.argv) < 4 or sys.argv[1] in ("-h", "--help"):
        sys.exit(__doc__)
    n, d, fn = int(sys.argv[1]), int(sys.argv[2]), sys.argv[3]
    procs = int(sys.argv[4]) if len(sys.argv) > 4 else 16
    K = int(sys.argv[5]) if len(sys.argv) > 5 else 1
    setup(n)
    tags = Counter()
    seen = set()
    jobs = []
    for ln in open(fn):
        if ln.startswith("#"):
            continue
        tag, b, c, a = ln.split()
        tags[tag] += 1
        if tag != "N%d" % K:
            continue
        B, C, Ap = bits(int(b, 16), n), bits(int(c, 16), n), bits(int(a, 16), n)
        key = (affine_canon((B, C), n), affine_canon((B, C, Ap), n))
        if key in seen:
            continue
        seen.add(key)
        jobs.append((Ap, B, C, K))
    print("# n=%d d=%d near-pencil lines by tag: %s; distinct defect-%d classes: %d"
          % (n, d, dict(tags), K, len(jobs)), flush=True)
    with Pool(procs, initializer=setup, initargs=(n,)) as pool:
        res = pool.map(job, jobs, chunksize=4)
    hits = {}
    for part in res:
        for p, T, ng, nb in part:
            hits.setdefault(p, set()).add(affine_canon(T, n))
    for p in sorted(hits):
        for T in sorted(hits[p]):
            print("ACC p=%d T=%s" % (p, T))
    print("# primes: " + " ".join("%d:%d" % (p, len(v)) for p, v in sorted(hits.items())))
    print("# largest accident prime in defect-%d stratum: %s" % (K, max(hits) if hits else None))


if __name__ == "__main__":
    main()
