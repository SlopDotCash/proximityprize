#!/usr/bin/env python3
"""Small-quotient toolkit: RS[F_p, mu_s, k] with exact arithmetic modulo a large prime.

Default prime: P1 = 2^30 (2^128 + 192) + 1 (the campaign's first benchmark prime, mu_{2^30} in F_P1).
Lists are computed exactly (all k-subsets interpolated), so every reported list size is a
certified lower bound for the field used; transfer to characteristic 0 is discussed in the report.
"""
from itertools import combinations
import random

P1 = (1 << 30) * ((1 << 128) + 192) + 1
P2 = (1 << 30) * (2 * (1 << 128) + 13) + 1


def is_probable_prime(p, rounds=20):
    if p < 2:
        return False
    small = [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37]
    for q in small:
        if p % q == 0:
            return p == q
    d, r = p - 1, 0
    while d % 2 == 0:
        d //= 2
        r += 1
    rng = random.Random(12345)
    for _ in range(rounds):
        a = rng.randrange(2, p - 1)
        x = pow(a, d, p)
        if x in (1, p - 1):
            continue
        for _ in range(r - 1):
            x = x * x % p
            if x == p - 1:
                break
        else:
            return False
    return True


class Field:
    def __init__(self, p=P1, s=16):
        assert (p - 1) % s == 0
        self.p = p
        self.s = s
        # find element of exact order s (s a power of two)
        g = 2
        while True:
            z = pow(g, (p - 1) // s, p)
            if pow(z, s // 2, p) != 1:
                break
            g += 1
        self.z = z
        self.pts = [pow(z, j, p) for j in range(s)]  # pts[j] = z^j
        self.inv = lambda a: pow(a, p - 2, p)

    # polynomial helpers: lists of coefficients, low degree first
    def pmul(self, a, b):
        p = self.p
        r = [0] * (len(a) + len(b) - 1)
        for i, x in enumerate(a):
            if x:
                for j, y in enumerate(b):
                    r[i + j] = (r[i + j] + x * y) % p
        return r

    def locator(self, S):
        """monic prod_{j in S} (X - z^j), coefficients low->high"""
        p = self.p
        poly = [1]
        for j in S:
            r = self.pts[j]
            new = [0] * (len(poly) + 1)
            for i, c in enumerate(poly):
                new[i + 1] = (new[i + 1] + c) % p
                new[i] = (new[i] - r * c) % p
            poly = new
        return poly

    def interp(self, xs, ys):
        """Lagrange interpolation, returns coefficient list of degree < len(xs)"""
        p = self.p
        m = len(xs)
        res = [0] * m
        for i in range(m):
            num = [1]
            den = 1
            for j in range(m):
                if j != i:
                    num = self.pmul(num, [(-xs[j]) % p, 1])
                    den = den * (xs[i] - xs[j]) % p
            c = ys[i] * self.inv(den) % p
            for d in range(m):
                res[d] = (res[d] + c * num[d]) % p
        return res

    def evalp(self, poly, x):
        p = self.p
        r = 0
        for c in reversed(poly):
            r = (r * x + c) % p
        return r


def word_list(F, w, k, t):
    """Exact list: all codewords (deg<k) agreeing with w (list of s values, index j <-> z^j)
    on at least t positions.  Returns dict coeff-tuple -> agreement set (frozenset of indices)."""
    s = F.s
    found = {}
    xs_all = F.pts
    # use the k-subset trick, but prune: every list member agrees on >= t >= k positions, so it is
    # the interpolant of some k-subset of its agreement set.  To avoid C(s,k) interpolations when
    # possible we fix the smallest agreement index.
    for K in combinations(range(s), k):
        c = F.interp([xs_all[j] for j in K], [w[j] for j in K])
        key = tuple(c)
        if key in found:
            continue
        agr = frozenset(j for j in range(s) if F.evalp(c, xs_all[j]) == w[j])
        if len(agr) >= t:
            found[key] = agr
    return found


def word_list_fast(F, w, k, t):
    """Same as word_list, but enumerates k-subsets containing a fixed anchor of the agreement set:
    a member with agreement set A is found from the k-subset of the k smallest elements of A.
    We enumerate (k)-subsets K and only accept c if min(A) == min(K) and K == first k of A."""
    s = F.s
    found = {}
    xs_all = F.pts
    for K in combinations(range(s), k):
        c = F.interp([xs_all[j] for j in K], [w[j] for j in K])
        agr = [j for j in range(s) if F.evalp(c, xs_all[j]) == w[j]]
        if len(agr) >= t and tuple(agr[:k]) == K:
            found[tuple(c)] = frozenset(agr)
    return found
