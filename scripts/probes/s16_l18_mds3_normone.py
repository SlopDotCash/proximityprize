#!/usr/bin/env python3
"""Lane 18: the norm-one group.  For p = -1 mod n (n = 2^nu, so p = 3 mod 4) the n-th roots of unity
live in F_{p^2} and are the F_p-points of the circle x^2 + y^2 = 1: the regular n-gon exists in the
affine plane over F_p.  Three chords are concurrent (or parallel) iff the 3 x 3 determinant of their
line coordinates vanishes in F_p; this is the same condition as Delta_0 = 0 in F_{p^2}.

p-sweep of the number of triples of pairwise-disjoint chords (one through the vertex 1) that are
concurrent over F_p, against the characteristic-0 count.
Usage: python3 s16_l18_mds3_normone.py 16 32
"""
import sys
import numpy as np
from s16_l18_mds3_psweep import is_prime, triples_for_b1, exact_zero


def circle_points(n, p):
    # F_{p^2} = F_p[i], i^2 = -1 ; find an element of order n in the norm-one group
    def mul(a, b):
        return ((a[0] * b[0] - a[1] * b[1]) % p, (a[0] * b[1] + a[1] * b[0]) % p)
    def power(a, e):
        r = (1, 0)
        while e:
            if e & 1:
                r = mul(r, a)
            a = mul(a, a)
            e >>= 1
        return r
    for x in range(1, p):
        for y in range(1, 50):
            g = power((x, y), (p * p - 1) // n)
            if power(g, n // 2) == (p - 1, 0):
                pts = [(1, 0)]
                for _ in range(n - 1):
                    pts.append(mul(pts[-1], g))
                assert all((c * c + s * s) % p == 1 for c, s in pts)
                return pts
    raise ValueError


def line(c, s, a, b, p):
    return ((s[a] - s[b]) % p, (c[b] - c[a]) % p, (c[a] * s[b] % p - c[b] * s[a] % p) % p)


def collect(n, p):
    pts = circle_points(n, p)
    c = np.array([q[0] for q in pts], dtype=np.int64)
    s = np.array([q[1] for q in pts], dtype=np.int64)
    out, total = [], 0
    for b1 in range(1, n):
        a2, b2, a3, b3 = triples_for_b1(n, b1)
        total += len(a2)
        l1 = line(c, s, 0, b1, p)
        l1 = tuple(int(v) for v in l1)
        l2 = line(c, s, a2, b2, p)
        l3 = line(c, s, a3, b3, p)
        det = (l1[0] * ((l2[1] * l3[2] - l2[2] * l3[1]) % p)
               - l1[1] * ((l2[0] * l3[2] - l2[2] * l3[0]) % p)
               + l1[2] * ((l2[0] * l3[1] - l2[1] * l3[0]) % p)) % p
        m = det == 0
        for t in zip(a2[m].tolist(), b2[m].tolist(), a3[m].tolist(), b3[m].tolist()):
            out.append((0, b1) + t)
    return out, total


def sweep(n):
    ps = []
    p = n - 1
    while len(ps) < 30:
        if p > n and is_prime(p):
            ps.append(p)
        p += n
    for target in (10 ** 4, 10 ** 5, 10 ** 6, 10 ** 7, 10 ** 8, 10 ** 9, 2 ** 31 - 10 ** 6):
        p = target - target % n - 1
        while not is_prime(p):
            p += n
        ps.append(p)
    rows, ref = [], None
    for p in sorted(set(ps), reverse=True):
        sing, total = collect(n, p)
        if ref is None:
            ref = set(e for e in sing if exact_zero(n, e))
            assert len(ref) == len(sing)
            print('n=%d: triples with a chord through 1: %d ; characteristic-0 concurrent: %d' % (n, total, len(ref)))
            print('   %12s %10s %10s' % ('p', 'singular', 'excess'))
        assert ref <= set(sing)
        rows.append((p, len(sing), len(sing) - len(ref)))
    for r in sorted(rows):
        print('   %12d %10d %10d' % r)


if __name__ == '__main__':
    for n in map(int, sys.argv[1:]):
        sweep(n)
