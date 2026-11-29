#!/usr/bin/env python3
"""Small exact toolkit for RS[F_P, mu_n, k] list structure (P a 61-bit prime, P = 1 mod 64).

Conventions (list-inverse-theorem.md, Section 0):
  N = n - k, agreement t = k + r, e = N - r errors.
  Centre functional Phi on K[X]_{<N}:  Phi(X^i) = s_{i+1} = sum_x u(x) x^{i+1}.
  Raw member: T in C(mu_n, e) with Phi(X^j Z_T) = 0 for 0 <= j < r.
  Exact member: raw member whose error vector has support exactly T.
"""
from itertools import combinations
import random

P = 2305843009213693953  # placeholder, replaced below by a verified prime

def is_prime(n):
    if n < 2:
        return False
    for q in [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37]:
        if n % q == 0:
            return n == q
    d, s = n - 1, 0
    while d % 2 == 0:
        d //= 2
        s += 1
    for a in [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37]:
        x = pow(a, d, n)
        if x in (1, n - 1):
            continue
        for _ in range(s - 1):
            x = x * x % n
            if x == n - 1:
                break
        else:
            return False
    return True

def find_prime(bits=61, mod=1024):
    c = ((1 << bits) // mod + 1) * mod + 1
    while not is_prime(c):
        c += mod
    return c

P = find_prime(61, 1024)

class Ctx:
    def __init__(self, n, k, p=None):
        self.p = p or P
        self.n, self.k, self.N = n, k, n - k
        p = self.p
        g = 2
        while True:
            z = pow(g, (p - 1) // n, p)
            if pow(z, n // 2, p) != 1:
                break
            g += 1
        self.z = z
        self.pts = [pow(z, j, p) for j in range(n)]
        self.idx = {v: j for j, v in enumerate(self.pts)}
        self._loc = {}

    def inv(self, a):
        return pow(a, self.p - 2, self.p)

    def loc(self, T):
        """coefficients (low->high) of Z_T = prod_{j in T}(X - z^j); T a tuple of indices"""
        T = tuple(sorted(T))
        if T in self._loc:
            return self._loc[T]
        p = self.p
        poly = [1]
        for j in T:
            r = self.pts[j]
            new = [0] * (len(poly) + 1)
            for i, c in enumerate(poly):
                new[i + 1] = (new[i + 1] + c) % p
                new[i] = (new[i] - r * c) % p
            poly = new
        self._loc[T] = poly
        return poly

    def phi_from_word(self, u):
        """u: list of n values (index j <-> z^j). Returns Phi as list of length N."""
        p = self.p
        return [sum(u[j] * pow(self.pts[j], i + 1, p) for j in range(self.n)) % p for i in range(self.N)]

    def apply(self, phi, poly, shift=0):
        p = self.p
        s = 0
        for i, c in enumerate(poly):
            if c:
                s += phi[i + shift] * c
        return s % p

    def raw_members(self, phi, r):
        e = self.N - r
        out = []
        for T in combinations(range(self.n), e):
            Z = self.loc(T)
            if all(self.apply(phi, Z, j) == 0 for j in range(r)):
                out.append(T)
        return out

    def error_vector(self, phi, T):
        """coefficients c_x (x in T) with Phi = sum_x c_x ev_x on K[X]_{<= e} where e = |T|,
        assuming T is a raw member at r = 1 (Phi(Z_T) = 0).  c_x = Phi(Z_{T\\x}) / Z_T'(x)."""
        p = self.p
        out = {}
        for x in T:
            rest = tuple(y for y in T if y != x)
            Zr = self.loc(rest)
            num = self.apply(phi, Zr, 0)
            den = 1
            for y in rest:
                den = den * (self.pts[x] - self.pts[y]) % p
            out[x] = num * self.inv(den) % p
        return out

    def ev(self, y, length):
        """evaluation functional at z^y on K[X]_{<length}"""
        p = self.p
        return [pow(self.pts[y], i, p) for i in range(length)]

    def ev0(self, length):
        return [1] + [0] * (length - 1)

    def evinf(self, length):
        return [0] * (length - 1) + [1]

    def comb_func(self, terms, length):
        p = self.p
        out = [0] * length
        for c, f in terms:
            for i in range(length):
                out[i] = (out[i] + c * f[i]) % p
        return out
