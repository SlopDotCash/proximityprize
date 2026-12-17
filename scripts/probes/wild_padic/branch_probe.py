#!/usr/bin/env python3
"""Branch type of the accidental pencils as covers of the projective line (lane 15, seed (c)).

A pencil with fibres A, B, C is the map phi = Z_A / Z_B : P^1 -> P^1 of degree d < p.  Its branch
locus is the zero set of D(t) = disc_X(Z_A - t Z_B), a polynomial of degree 2d - 2 in t.  If D is
squarefree the cover is simply branched over 2d - 2 distinct points: it is a general point of the
Hurwitz space of degree-d covers, which has dimension 2d - 2 - 3 = 2d - 5 after the action of
PGL_2 on the target.  Such a cover lifts to characteristic 0 (tame, Grothendieck) but is not
rigid, so no field-of-moduli argument constrains it.

For each published accident certificate this probe computes D(t) over F_p exactly and reports
deg D, deg gcd(D, D') and the ramification of phi at X = 0 and X = infinity.
usage: branch_probe.py            (standard library only; needs depth_probe.py alongside)
"""
import sys
import os

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from depth_probe import CERTS, locator


def trim(a):
    while a and a[-1] == 0:
        a = a[:-1]
    return a


def pdivmod(a, b, p):
    a = a[:]
    inv = pow(b[-1], -1, p)
    q = [0] * max(len(a) - len(b) + 1, 0)
    for i in range(len(a) - len(b), -1, -1):
        c = a[i + len(b) - 1] * inv % p
        q[i] = c
        if c:
            for j, y in enumerate(b):
                a[i + j] = (a[i + j] - c * y) % p
    return q, trim(a[:len(b) - 1])


def pgcd(a, b, p):
    a, b = trim(a[:]), trim(b[:])
    while b:
        a, b = b, pdivmod(a, b, p)[1]
    return a


def deriv(a, p):
    return trim([(k * c) % p for k, c in enumerate(a)][1:])


def resultant(a, b, p):
    """Resultant of a and b over F_p by the Euclidean algorithm."""
    a, b = trim(a[:]), trim(b[:])
    res = 1
    while True:
        if not b:
            return 0
        if len(b) == 1:
            return res * pow(b[0], len(a) - 1, p) % p
        r = pdivmod(a, b, p)[1]
        da, db, dr = len(a) - 1, len(b) - 1, len(r) - 1
        if da % 2 and db % 2:
            res = -res % p
        if not r:
            return 0
        res = res * pow(b[-1], da - dr, p) % p
        a, b = b, r


def interpolate(xs, ys, p):
    n = len(xs)
    coef = [0] * n
    for i in range(n):
        num = [1]
        den = 1
        for j in range(n):
            if j != i:
                num = [(u - xs[j] * v) % p for u, v in zip([0] + num, num + [0])]
                den = den * (xs[i] - xs[j]) % p
        s = ys[i] * pow(den, -1, p) % p
        for k in range(n):
            coef[k] = (coef[k] + s * num[k]) % p
    return trim(coef)


def main(argv):
    if len(argv) > 1:
        print(__doc__)
        return
    for (n, p, g, A, B, C) in CERTS:
        d = len(A)
        pts = [pow(g, i, p) for i in range(n)]
        ZA, ZB = (locator([pts[i] for i in S], p) for S in (A, B))
        xs = list(range(2, 2 + 2 * d + 2))
        ys = []
        for t in xs:
            f = trim([(x - t * y) % p for x, y in zip(ZA, ZB)])
            assert len(f) == d + 1
            # Res(f, f') = +- lc(f) disc(f) and lc(f) = 1 - t
            ys.append(resultant(f, deriv(f, p), p) * pow((1 - t) % p, -1, p) % p)
        D = interpolate(xs, ys, p)
        gdeg = len(pgcd(D, deriv(D, p), p)) - 1
        # ramification of phi at 0: order of vanishing of Z_A Z_B(0) - Z_B Z_A(0) at X = 0
        h = trim([(x * ZB[0] - y * ZA[0]) % p for x, y in zip(ZA, ZB)])
        e0 = next(k for k, c in enumerate(h) if c)
        h2 = trim([(x - y) % p for x, y in zip(ZA, ZB)])
        einf = d - (len(h2) - 1)
        print("(n, d, p) = (%d, %d, %d): deg D = %d (2d - 2 = %d), deg gcd(D, D') = %d, "
              "e_0 = %d, e_infinity = %d, Hurwitz dimension 2d - 5 = %d"
              % (n, d, p, len(D) - 1, 2 * d - 2, gdeg, e0, einf, 2 * d - 5))


if __name__ == "__main__":
    main(sys.argv)
