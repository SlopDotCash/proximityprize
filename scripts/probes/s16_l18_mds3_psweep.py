#!/usr/bin/env python3
"""Lane 18: MDS(3) defect of the dimension-three Reed-Solomon code on mu_n in F_p, p-sweep.

Counts unordered triples of pairwise-disjoint pairs of mu_n (one pair containing 1; multiply by
n/6 for all) that are in involution over F_p,
    (a1-b2)(a2-b3)(a3-b1) = (a1-b3)(a2-b1)(a3-b2)   in F_p,
and compares with the characteristic-0 count (families P, D, M, T of
s16_l18_polygon_concurrency.py).  Also reports the largest number of chords through a point that
is not dihedral (IL constant) over F_p.

Usage: python3 s16_l18_mds3_psweep.py sweep 16 32         # p-sweep
       python3 s16_l18_mds3_psweep.py char0 64            # exact char-0 count at n by 2-prime filter + exact check
       python3 s16_l18_mds3_psweep.py dense 32 300000     # all primes p = 1 mod n below a bound
"""
import sys, itertools
import numpy as np
from collections import Counter


def is_prime(m):
    if m < 2:
        return False
    for q in (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37):
        if m % q == 0:
            return m == q
    d, s = m - 1, 0
    while d % 2 == 0:
        d //= 2
        s += 1
    for a in (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37):
        x = pow(a, d, m)
        if x in (1, m - 1):
            continue
        for _ in range(s - 1):
            x = x * x % m
            if x == m - 1:
                break
        else:
            return False
    return True


def root_of_order(n, p):
    for g in range(2, p):
        z = pow(g, (p - 1) // n, p)
        if pow(z, n // 2, p) == p - 1:
            return z
    raise ValueError


def triples_for_b1(n, b1):
    rest = np.array([x for x in range(1, n) if x != b1], dtype=np.int64)
    i, j = np.triu_indices(len(rest), 1)
    A, B = rest[i], rest[j]            # all pairs from rest
    u, v = np.triu_indices(len(A), 1)
    a2, b2, a3, b3 = A[u], B[u], A[v], B[v]
    ok = (a3 != a2) & (a3 != b2) & (b3 != a2) & (b3 != b2)
    return a2[ok], b2[ok], a3[ok], b3[ok]


def singular_mask(n, p, z, b1, a2, b2, a3, b3):
    pw = np.array([pow(z, e, p) for e in range(n)], dtype=np.int64)
    A1 = 1
    B1 = int(pw[b1])
    A2, B2, A3, B3 = pw[a2], pw[b2], pw[a3], pw[b3]
    L = (A1 - B2) % p * ((A2 - B3) % p) % p * ((A3 - B1) % p) % p
    R = (A1 - B3) % p * ((A2 - B1) % p) % p * ((A3 - B2) % p) % p
    return L == R


def exact_zero(n, e):
    h = n // 2
    c = [0] * h
    a1, b1, a2, b2, a3, b3 = e
    def add(E, s):
        E %= n
        if E >= h:
            c[E - h] -= s
        else:
            c[E] += s
    for (s1, x1) in ((1, a1), (-1, b2)):
        for (s2, x2) in ((1, a2), (-1, b3)):
            for (s3, x3) in ((1, a3), (-1, b1)):
                add(x1 + x2 + x3, s1 * s2 * s3)
    for (s1, x1) in ((1, a1), (-1, b3)):
        for (s2, x2) in ((1, a2), (-1, b1)):
            for (s3, x3) in ((1, a3), (-1, b2)):
                add(x1 + x2 + x3, -s1 * s2 * s3)
    return not any(c)


def collect(n, p, z):
    """all singular triples over F_p having a pair {0,b1} (as exponent tuples)."""
    out = []
    total = 0
    for b1 in range(1, n):
        a2, b2, a3, b3 = triples_for_b1(n, b1)
        # avoid double counting: the pair containing 0 is unique, so each triple appears once
        total += len(a2)
        m = singular_mask(n, p, z, b1, a2, b2, a3, b3)
        for t in zip(a2[m].tolist(), b2[m].tolist(), a3[m].tolist(), b3[m].tolist()):
            out.append((0, b1) + t)
    return out, total


def il_constant(n, sing):
    """largest number of chords through the meet of two non-dihedral chords, from the list of
    singular triples that contain a chord through 0 (every pair of chords is a rotation of one
    with a chord through 0)."""
    cnt = Counter()
    for (a1, b1, a2, b2, a3, b3) in sing:
        c1 = (a1, b1)
        for c2 in ((a2, b2), (a3, b3)):
            dih = ((a1 + b1 - c2[0] - c2[1]) % n == 0) or ((b1 - a1) % n == n // 2 and (c2[1] - c2[0]) % n == n // 2)
            if not dih:
                cnt[(c1, c2)] += 1
    return 2 + max(cnt.values()) if cnt else 2


def primes_for(n, count_small, big):
    ps = []
    p = n + 1
    while len(ps) < count_small:
        if is_prime(p):
            ps.append(p)
        p += n
    for target in big:
        p = target - (target % n) + 1
        while not is_prime(p):
            p += n
        ps.append(p)
    return ps


def sweep(n):
    big = [10 ** 4, 3 * 10 ** 4, 10 ** 5, 3 * 10 ** 5, 10 ** 6, 3 * 10 ** 6, 10 ** 7, 3 * 10 ** 7, 10 ** 8,
           3 * 10 ** 8, 10 ** 9, 2 * 10 ** 9, 2 ** 31 - 10 ** 6]
    ps = primes_for(n, 25, big)
    # char-0 reference: two largest primes agree + exact check
    ref = None
    rows = []
    for p in sorted(set(ps), reverse=True):
        z = root_of_order(n, p)
        sing, total = collect(n, p, z)
        if ref is None:
            ex = [e for e in sing if exact_zero(n, e)]
            ref = set(ex)
            print('n=%d: triples with a chord through 1: %d ; char-0 concurrent (exact): %d ; char-0 IL constant %d'
                  % (n, total, len(ref), il_constant(n, ex)))
            print('   %12s %10s %10s %12s %6s' % ('p', 'singular', 'excess', 'triples/p', 'IL_p'))
        assert ref <= set(sing)
        rows.append((p, len(sing), len(sing) - len(ref), total / p, il_constant(n, sing)))
    for r in sorted(rows):
        print('   %12d %10d %10d %12.3f %6d' % r)


def char0(n):
    ps = primes_for(n, 0, [2 ** 31 - 10 ** 7, 2 ** 31 - 10 ** 6])
    z = [root_of_order(n, p) for p in ps]
    tot = 0
    sing = []
    for b1 in range(1, n):
        a2, b2, a3, b3 = triples_for_b1(n, b1)
        tot += len(a2)
        m = singular_mask(n, ps[0], z[0], b1, a2, b2, a3, b3) & singular_mask(n, ps[1], z[1], b1, a2, b2, a3, b3)
        for t in zip(a2[m].tolist(), b2[m].tolist(), a3[m].tolist(), b3[m].tolist()):
            e = (0, b1) + t
            if exact_zero(n, e):
                sing.append(e)
    print('n=%d: triples with a chord through 1: %d ; concurrent in characteristic 0 (exact): %d ; all triples: %d of %d ; IL constant %d'
          % (n, tot, len(sing), len(sing) * n // 6, tot * n // 6, il_constant(n, sing)))
    return sing


def _dense_one(args):
    n, p, nref = args
    z = root_of_order(n, p)
    sing, total = collect(n, p, z)
    return (p, len(sing) - nref, il_constant(n, sing))


def dense(n, pmax, procs=6):
    """every prime p = 1 mod n up to pmax: excess of singular triples over characteristic 0."""
    from multiprocessing import Pool
    pref = primes_for(n, 0, [2 ** 31 - 10 ** 6])[0]
    sing, total = collect(n, pref, root_of_order(n, pref))
    ref = [e for e in sing if exact_zero(n, e)]
    nref = len(ref)
    ps = [p for p in range(n + 1, pmax, n) if is_prime(p)]
    with Pool(procs) as pool:
        res = pool.map(_dense_one, [(n, p, nref) for p in ps], chunksize=4)
    bad = [(p, ex, il) for (p, ex, il) in res if ex != 0]
    print('n=%d: %d primes p = 1 mod n below %d ; char-0 count %d (triples with a chord through 1: %d)'
          % (n, len(ps), pmax, nref, total))
    print('   primes with extra singular triples: %d ; largest: %s' % (len(bad), bad[-1][0] if bad else None))
    print('   primes with IL_p > 3: %d ; largest: %s' % (sum(1 for b in res if b[2] > 3),
                                                      max([b[0] for b in res if b[2] > 3], default=None)))
    print('   list (p, excess, IL_p) of the last 40 primes with excess:')
    for b in bad[-40:]:
        print('      %9d %8d %3d' % b)


if __name__ == '__main__':
    mode = sys.argv[1]
    if mode == 'dense':
        dense(int(sys.argv[2]), int(sys.argv[3]))
        sys.exit(0)
    for n in map(int, sys.argv[2:]):
        if mode == 'sweep':
            sweep(n)
        else:
            char0(n)
