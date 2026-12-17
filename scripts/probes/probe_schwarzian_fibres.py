#!/usr/bin/env python3
"""Integer and formal-series controls for schwarzian-fibres.md. No numerical tolerances."""

import argparse
from math import prod
from random import Random

P = 998244353
N = 2**30
GAP = 12583044
ORDER = 9


def check(ok, *detail):
    if not ok:
        raise ArithmeticError(detail)


def inverse(c):
    return pow(c, -1, P)


class Jet:
    """A truncated power series over F_p around a specified source site."""

    def __init__(self, seq):
        self.v = tuple(a % P for a in seq) if not isinstance(seq, int) else (seq % P,)
        self.v = self.v[:ORDER] + (0,) * max(0, ORDER - len(self.v))

    def __add__(self, other):
        w = other if isinstance(other, Jet) else Jet(other)
        return Jet(a + b for a, b in zip(self.v, w.v))

    __radd__ = __add__

    def __neg__(self):
        return Jet(-a for a in self.v)

    def __sub__(self, other):
        return self + (-other)

    def __rsub__(self, other):
        return (-self) + other

    def __mul__(self, other):
        if isinstance(other, int):
            return Jet(a * other for a in self.v)
        return Jet(sum(self.v[j] * other.v[i - j] for j in range(i + 1)) for i in range(ORDER))

    __rmul__ = __mul__

    def __truediv__(self, other):
        if isinstance(other, int):
            return self * inverse(other)
        v = []
        s = inverse(other.v[0])
        for i, a in enumerate(self.v):
            v.append((a - sum(other.v[i - j] * v[j] for j in range(i))) * s % P)
        return Jet(v)

    def __pow__(self, n):
        check(n >= 0)
        if n == 0:
            return Jet(1)
        if n % 2:
            return self * (self ** (n - 1))
        v = self ** (n // 2)
        return v * v

    def dx(self):
        return Jet(i * a for i, a in enumerate(self.v) if i)


def schwarzian(u):
    return u.dx().dx().dx() / u.dx() - 3 * (u.dx().dx() / u.dx()) ** 2 / 2


def evaluate(n, x, t):
    u = x**n
    du = u.dx() / t.dx()
    ddu = du.dx() / t.dx()
    c = (schwarzian(t) - schwarzian(u)) / (6 * t.dx() ** 2)
    b = t - 2 * du * (u - 1) / (2 * du**2 - (u - 1) * ddu)
    check(not any((b.dx() / t.dx() - 3 * c * (b - t) ** 2).v[: ORDER - 3]), n, x.v[0])
    a = t.v[0]
    check(not any((b - a - c * (t - a) ** 3).v[:4]), n, x.v[0])
    return c.v[0], (c.dx() / t.dx()).v[0]


def jets():
    rng = Random(570)
    trials = hits = 0
    for n in (16, 32, 64, 256, 1024):
        z = pow(3, (P - 1) // n, P)
        roots = [pow(z, i, P) for i in range(n)]
        check(len(set(roots)) == n and P > 100 * n * n)
        for h in (4, 5, 7, 8):
            for _ in range(4):
                subset = rng.sample(roots, h)
                shift = rng.randint(2, P - 1)
                if shift in subset:
                    continue
                data = []
                for x0 in subset:
                    x = Jet((x0, 1))
                    t = prod(x - y for y in subset) / (x - shift) ** h
                    data.append(evaluate(n, x, t))
                    hits += 1
                # Distinct C values give a Vandermonde test for the four-conjugate step.
                if len(set(c for c, _ in data)) >= 4:
                    trials += 1
        for h in (2, 4, 8):
            cvals, dvals = [], []
            for x0 in roots[:h]:
                x = Jet((x0, 1))
                u = x**h
                v = x ** (h // 2)
                cvals.append(evaluate(n, x, (u + 1) / (u + 3)))
                # The trace has derivative zero at v=1. Move the branch set off this fibre.
                v = 2 * v
                dvals.append(evaluate(n, x, v + Jet(1) / v))
                hits += 2
            check(len(cvals) == len(dvals) == h and all(len(v) == 2 for v in cvals + dvals))
            # Over points in a single cyclic orbit the score and its derivative coincide.
            orbit = [evaluate(n, Jet((r, 1)), Jet((r, 1)) ** h) for r in roots[:: n // h]]
            check(len(set(orbit)) == 1)
            trace = []
            for r in roots[:: n // (h // 2)]:
                x = Jet((r, 1))
                v = 2 * x ** (h // 2)
                trace.append(evaluate(n, x, v + Jet(1) / v))
            check(len(set(trace)) == 1)
            hits += len(orbit) + len(trace)
    check(trials >= 70)
    print("verified source jets and four-distinct specializations", hits, trials)


def arithmetic():
    minimum = 10**6
    for q in range(152, 257):
        for u in range(q, 257):
            degree = 4 * q - u - 11
            free = 2 * (degree + 1 + degree + 5) - 9 * q
            check(free == 7 * q - 4 * u - 32 > 0)
            minimum = min(minimum, free)
    check(minimum == 8)
    print("minimum excess over contact equations", minimum)
    check(6 * 16 // 2 + 4 * 24 == 144)
    # The lopsided case of exactly four branches splitting into two pairs is included.
    for mult in ((4,), (3, 1), (2, 2)):
        check(sum(a * (a - 1) // 2 for a in mult) >= 2)
    print("bad and good fibre caps", 48, 96)
    candidates = [
        (2**i * d, i, d) for i in range(32) for d in (1, 2, 3) if N // 256 <= 2**i * d <= 5064819
    ]
    check(candidates == [(4194304, 21, 2), (4194304, 22, 1)])
    check(3 * 4194304 < GAP <= 4 * 4194304)
    print("residual symmetry cases, including equality", candidates)


if __name__ == "__main__":
    argparse.ArgumentParser(description=__doc__, allow_abbrev=False).parse_args()
    arithmetic()
    jets()
