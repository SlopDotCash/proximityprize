#!/usr/bin/env python3
"""The mod-p root counter of a pencil member (lane 15, seed (b)).

For f in F_p[X] and n | p - 1 the number of roots of f in mu_n is

    R(f) = n - n * sum_{n | j} [X^j] f^(p-1)        (mod p),

an exact integer because 0 <= R <= n < p.  (f(x)^(p-1) is 1 or 0 according as f(x) != 0 or = 0,
and the sum of x^j over mu_n is n or 0 according as n | j or not.)  For a pencil
f_a = a Z_A + (1 - a) Z_B the right-hand side is a polynomial of degree at most p - 1 in a, and
the pencil has a further completely split fibre exactly at the a with R(f_a) = d.  This is the
Stickelberger / Hasse-Witt form of the split-fibre condition.  The probe checks the identity for
every a in F_p at each accident certificate and prints the distribution of R.
usage: root_counter.py            (standard library only; needs depth_probe.py alongside)
"""
import sys
import os
from collections import Counter

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from depth_probe import CERTS, locator


def mulmod(a, b, n, p):
    r = [0] * n
    for i, x in enumerate(a):
        if x:
            for j, y in enumerate(b):
                if y:
                    k = i + j
                    if k >= n:
                        k -= n
                    r[k] = (r[k] + x * y) % p
    return r


def powmod(f, e, n, p):
    r = [1] + [0] * (n - 1)
    while e:
        if e & 1:
            r = mulmod(r, f, n, p)
        f = mulmod(f, f, n, p)
        e >>= 1
    return r


def main(argv):
    if len(argv) > 1:
        print(__doc__)
        return
    for (n, p, g, A, B, C) in CERTS:
        d = len(A)
        pts = [pow(g, i, p) for i in range(n)]
        ZA, ZB = (locator([pts[i] for i in S], p) for S in (A, B))
        hist = Counter()
        split = []
        for a in range(p):
            f = [(a * x + (1 - a) * y) % p for x, y in zip(ZA, ZB)] + [0] * (n - d - 1)
            direct = sum(1 for x in pts
                         if sum(c * pow(x, k, p) for k, c in enumerate(f)) % p == 0)
            const = powmod(f, p - 1, n, p)[0]
            assert (n - n * const) % p == direct, (n, p, a)
            hist[direct] += 1
            if direct == d:
                split.append(a)
        print("(n, d, p) = (%d, %d, %d): identity verified for all %d values of a; "
              "distribution of R(f_a): %s; completely split members at a = %s"
              % (n, d, p, p, dict(sorted(hist.items())), split))


if __name__ == "__main__":
    main(sys.argv)
