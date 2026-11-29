#!/usr/bin/env python3
"""Exact arithmetic in Z[zeta_N], N a power of two (Phi_N = X^(N/2) + 1).

Elements are tuples of length N/2 of Python ints (coefficients of 1, z, ..., z^(N/2-1)).
Used by the transfer point-counting probes (research/transfer-point-counting.md).
"""


class Cyc:
    def __init__(self, N):
        assert N >= 2 and N & (N - 1) == 0
        self.N = N
        self.h = N // 2

    def zero(self):
        return [0] * self.h

    def one(self):
        v = [0] * self.h
        v[0] = 1
        return v

    def root(self, k):
        """zeta^k."""
        k %= self.N
        v = [0] * self.h
        if k < self.h:
            v[k] = 1
        else:
            v[k - self.h] = -1
        return v

    def add(self, a, b):
        return [x + y for x, y in zip(a, b)]

    def sub(self, a, b):
        return [x - y for x, y in zip(a, b)]

    def neg(self, a):
        return [-x for x in a]

    def scal(self, c, a):
        return [c * x for x in a]

    def mul(self, a, b):
        h = self.h
        r = [0] * h
        for i, x in enumerate(a):
            if x == 0:
                continue
            for j, y in enumerate(b):
                if y == 0:
                    continue
                k = i + j
                if k < h:
                    r[k] += x * y
                else:
                    r[k - h] -= x * y
        return r

    def is_zero(self, a):
        return all(x == 0 for x in a)

    def det3(self, M):
        (a, b, c), (d, e, f), (g, h, i) = M
        m = self.mul
        t1 = m(a, self.sub(m(e, i), m(f, h)))
        t2 = m(b, self.sub(m(d, i), m(f, g)))
        t3 = m(c, self.sub(m(d, h), m(e, g)))
        return self.add(self.sub(t1, t2), t3)

    def locator(self, exps):
        """Coefficients (low to high) of prod (X - zeta^e) as list of elements."""
        poly = [self.one()]
        for e in exps:
            r = self.root(e)
            new = [self.zero() for _ in range(len(poly) + 1)]
            for i, c in enumerate(poly):
                new[i + 1] = self.add(new[i + 1], c)
                new[i] = self.sub(new[i], self.mul(c, r))
            poly = new
        return poly
