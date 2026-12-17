#!/usr/bin/env python3
"""Lane 18: the fold family -- three codewords of RS[domain, 2d] at relative distance <= 1/4 + 1/n
from one word, on ANY domain that is a union of four d-point fibres of a degree-d polynomial g.
(Counting companion of the Lean theorem S16L18.fold_three_codewords.)

Domains tested over F_p:  mu_{4d}  (g = X^d)  and the Dickson domains
L_theta = {y + theta/y : y in mu_{4d}}  (g = D_d(X, theta), D_d(y + theta/y) = y^d + theta^d/y^d).
For each: codewords 0, pB = V (g - c1), pC = alpha V (g - c2), word w = pB on the fibre g = c3 and 0
elsewhere, V the locator of d-1 points of the fourth fibre.  Reports degrees and agreements.
"""
import sys, random


def is_prime(m):
    if m < 2:
        return False
    i = 2
    while i * i <= m:
        if m % i == 0:
            return False
        i += 1
    return True


def dickson(d, x, th, p):
    a, b = 2, x          # D_0 = 2, D_1 = x, D_j = x D_{j-1} - th D_{j-2}
    if d == 0:
        return a
    for _ in range(d - 1):
        a, b = b, (x * b - th * a) % p
    return b


def run(d, p, theta, rnd):
    n = 4 * d
    for gg in range(2, p):
        z = pow(gg, (p - 1) // n, p)
        if pow(z, n // 2, p) == p - 1:
            break
    ys = [pow(z, e, p) for e in range(n)]
    dom = [(y + theta * pow(y, p - 2, p)) % p for y in ys]
    assert len(set(dom)) == n
    gval = [dickson(d, x, theta, p) if theta else pow(x, d, p) for x in dom]
    fibres = {}
    for x, v in zip(dom, gval):
        fibres.setdefault(v, []).append(x)
    assert len(fibres) == 4 and all(len(f) == d for f in fibres.values())
    c1, c2, c3, c4 = list(fibres)
    roots = fibres[c4][:d - 1]
    def V(x):
        r = 1
        for t in roots:
            r = r * (x - t) % p
        return r
    alpha = (c3 - c1) * pow(c3 - c2, p - 2, p) % p
    pA = lambda x, v: 0
    pB = lambda x, v: V(x) * (v - c1) % p
    pC = lambda x, v: alpha * V(x) % p * (v - c2) % p
    w = [pB(x, v) if v == c3 else 0 for x, v in zip(dom, gval)]
    ag = [sum(1 for x, v, wx in zip(dom, gval, w) if f(x, v) == wx) for f in (pA, pB, pC)]
    k = 2 * d
    print('  d=%d n=%d k=%d theta=%d: deg pB = deg pC = %d < k ; agreements %s ; sum %d vs n+2k = %d ; '
          'relative distance of the worst codeword %.4f (1/4 + 1/n = %.4f, L=2 Singleton radius 1/3)'
          % (d, n, k, theta, 2 * d - 1, ag, sum(ag), n + 2 * k, 1 - min(ag) / n, 0.25 + 1 / n))
    assert ag == [3 * d, 3 * d - 1, 3 * d - 1]


if __name__ == '__main__':
    rnd = random.Random(18)
    for d in (4, 8, 16, 64):
        n = 4 * d
        p = 10 ** 9 - (10 ** 9 % n) + 1
        while not is_prime(p):
            p += n
        print('p=%d' % p)
        run(d, p, 0, rnd)
        for _ in range(2):
            th = rnd.randrange(2, p)
            run(d, p, th, rnd)
