#!/usr/bin/env python3
"""Exact regression for semilinear orbit-rank amplification (standard library only).

This is computational evidence, separate from PrizeGaloisRank.lean's universal proof.
All subsets and ordered pairs of subsets are checked for each listed row family.
No floating-point arithmetic, external services, or files are used.
"""

if __name__ == "__main__":
    import argparse

    argparse.ArgumentParser(description=__doc__, allow_abbrev=False).parse_args()
    if not __debug__:
        raise SystemExit("Run the verifier without -O or -OO to keep its checks enabled.")

from fractions import Fraction as Q
from functools import lru_cache
from itertools import product
import json


def trim(p):
    p = list(p)
    while p and p[-1] == 0:
        p.pop()
    return p


def padd(a, b):
    return trim(
        [
            (a[i] if i < len(a) else 0) + (b[i] if i < len(b) else 0)
            for i in range(max(len(a), len(b)))
        ]
    )


def pmul(a, b):
    out = [Q(0)] * max(0, len(a) + len(b) - 1)
    for i, x in enumerate(a):
        for j, y in enumerate(b):
            out[i + j] += x * y
    return trim(out)


def pdiv(a, b):
    a, b = trim(a), trim(b)
    assert b
    quotient = [Q(0)] * max(0, len(a) - len(b) + 1)
    while len(a) >= len(b):
        d, c = len(a) - len(b), a[-1] / b[-1]
        quotient[d] += c
        for j, x in enumerate(b):
            a[d + j] -= c * x
        a = trim(a)
    return trim(quotient), a


class Cyclotomic:
    """Q[X]/(X^(M/2)+1), for dyadic M, in the integral power basis."""

    def __init__(self, m):
        assert m >= 4 and m & (m - 1) == 0
        self.m, self.d = m, m // 2
        self.zero = (Q(0),) * self.d
        self.one = (Q(1),) + (Q(0),) * (self.d - 1)
        self.labels = tuple(range(1, m, 2))
        self.name = f"Q(zeta_{m})"

    def add(self, a, b):
        return tuple(x + y for x, y in zip(a, b))

    def sub(self, a, b):
        return tuple(x - y for x, y in zip(a, b))

    @lru_cache(maxsize=100000)
    def mul(self, a, b):
        out = [Q(0)] * self.d
        for i, x in enumerate(a):
            for j, y in enumerate(b):
                out[(i + j) % self.d] += (-1 if i + j >= self.d else 1) * x * y
        return tuple(out)

    @lru_cache(maxsize=10000)
    def inv(self, a):
        assert a != self.zero
        r0, r1 = [Q(1)] + [Q(0)] * (self.d - 1) + [Q(1)], trim(a)
        t0, t1 = [], [Q(1)]
        while r1:
            q, r2 = pdiv(r0, r1)
            r0, r1 = r1, r2
            t0, t1 = t1, padd(t0, [-c for c in pmul(q, t1)])
        assert len(r0) == 1 and r0[0] != 0
        out = [Q(0)] * self.d
        for j, c in enumerate(t0):
            out[j % self.d] += (-1 if (j // self.d) % 2 else 1) * c / r0[0]
        result = tuple(out)
        assert self.mul(a, result) == self.one
        return result

    def root(self, j):
        out = [Q(0)] * self.d
        j %= self.m
        out[j % self.d] = Q(-1 if j >= self.d else 1)
        return tuple(out)

    def shift(self, a, x):
        out = self.zero
        for j, c in enumerate(x):
            out = self.add(out, tuple(c * y for y in self.root(a * j)))
        return out

    def compose(self, a, b):
        return a * b % self.m


class BinaryField:
    """Exact polynomial-basis GF(2^d); inverses exhaustively validate the modulus."""

    def __init__(self, d, modulus):
        self.d, self.modulus = d, modulus
        self.zero, self.one = 0, 1
        self.labels = tuple(range(d))
        self.name = f"GF(2^{d})"
        assert modulus.bit_length() == d + 1
        for a in range(1, 1 << d):
            assert self.mul(a, self.inv(a)) == 1

    def add(self, a, b):
        return a ^ b

    sub = add

    def mul(self, a, b):
        c = 0
        while b:
            if b & 1:
                c ^= a
            b >>= 1
            a <<= 1
            if a & (1 << self.d):
                a ^= self.modulus
        return c

    def power(self, a, n):
        out = 1
        while n:
            if n & 1:
                out = self.mul(out, a)
            a = self.mul(a, a)
            n >>= 1
        return out

    def inv(self, a):
        assert a
        return self.power(a, (1 << self.d) - 2)

    def root(self, j):
        return self.power(2, j)

    def shift(self, a, x):
        return self.power(x, 1 << a)

    def compose(self, a, b):
        return (a + b) % self.d


class Rationals:
    zero, one = Q(0), Q(1)
    add = staticmethod(lambda a, b: a + b)
    sub = staticmethod(lambda a, b: a - b)
    mul = staticmethod(lambda a, b: a * b)
    inv = staticmethod(lambda a: 1 / a)


def coefficient(field, x, j):
    return x[j] if isinstance(field, Cyclotomic) else ((x >> j) & 1)


def rank(field, rows):
    a = [list(row) for row in rows]
    if not a:
        return 0
    r = 0
    for c in range(len(a[0])):
        pivot = next((i for i in range(r, len(a)) if a[i][c] != field.zero), None)
        if pivot is None:
            continue
        a[r], a[pivot] = a[pivot], a[r]
        inverse = field.inv(a[r][c])
        a[r] = [field.mul(inverse, x) for x in a[r]]
        for i in range(r + 1, len(a)):
            coefficient = a[i][c]
            if coefficient != field.zero:
                a[i] = [field.sub(x, field.mul(coefficient, y)) for x, y in zip(a[i], a[r])]
        r += 1
        if r == len(a):
            break
    return r


def check(field):
    labels = field.labels
    n, width = len(labels), min(4, field.d)
    z, o = field.zero, field.one
    seed = tuple(field.root(j) for j in range(width))
    second = tuple(field.add(field.root(2 * j + 1), field.root(j + 2)) for j in range(width))
    families = [
        (),
        ((z,) * width,),
        ((o,) + (z,) * (width - 1),),
        (seed,),
        (seed, seed),
        (seed, second),
        tuple(tuple(o if i == j else z for j in range(width)) for i in range(width)),
    ]
    masks = range(1 << n)
    subsets = [tuple(labels[j] for j in range(n) if mask >> j & 1) for mask in masks]
    positions = {g: j for j, g in enumerate(labels)}
    products = [
        [
            sum(1 << positions[g] for g in {field.compose(a, b) for a in A for b in B})
            for B in subsets
        ]
        for A in subsets
    ]
    checks = 0
    nonzero_equality = 0
    descent_checks = 0
    scalar_restriction_checks = 0
    base = Rationals() if isinstance(field, Cyclotomic) else BinaryField(1, 0b11)
    for rows in families:
        for a, b, row in product(labels, labels, rows):
            for x in row:
                assert field.shift(a, field.shift(b, x)) == field.shift(field.compose(a, b), x)
        ranks = [
            rank(field, [tuple(field.shift(g, x) for x in row) for g in A for row in rows])
            for A in subsets
        ]
        full = ranks[-1]
        # Independent base-field calculation of the manuscript's expansion rank.
        expansion = [
            [coefficient(field, x, j) for x in row] for row in rows for j in range(field.d)
        ]
        assert rank(base, expansion) == full
        descent_checks += 1
        # A second rank algorithm: restrict K-linear spans to the base field.
        for mask in (0, 1, (1 << n) - 1):
            shifted = [tuple(field.shift(g, x) for x in row) for g in subsets[mask] for row in rows]
            expanded_span = [
                [
                    coefficient(field, field.mul(field.root(j), x), t)
                    for x in row
                    for t in range(field.d)
                ]
                for row in shifted
                for j in range(field.d)
            ]
            assert rank(base, expanded_span) == field.d * ranks[mask]
            scalar_restriction_checks += 1
        for a, A in enumerate(subsets):
            assert len(A) * full <= n * ranks[a]
            for b in masks:
                ab = products[a][b]
                assert ranks[ab] <= ranks[a] * ranks[b]
                lhs, rhs = ab.bit_count() * full, n * ranks[a] * ranks[b]
                assert lhs <= rhs
                checks += 1
                nonzero_equality += lhs == rhs and lhs > 0
    # Nontrivial automorphisms need not be linear over the coefficient field.
    assert any(field.shift(a, field.root(1)) != field.root(1) for a in labels)
    # Elementary rank controls, including characteristic two and a repeated row.
    assert rank(field, [seed, seed]) == 1
    assert rank(field, [[o, z], [z, o]]) == 2
    return dict(
        field=field.name,
        group_order=n,
        width=width,
        families=len(families),
        mixed_subset_checks=checks,
        positive_equalities=nonzero_equality,
        descent_checks=descent_checks,
        scalar_restriction_checks=scalar_restriction_checks,
    )


def main():
    fields = [Cyclotomic(m) for m in (4, 8, 16)]
    fields += [BinaryField(2, 0b111), BinaryField(3, 0b1011), BinaryField(4, 0b10011)]
    results = [check(f) for f in fields]
    print(
        json.dumps(
            dict(
                status="PASS",
                arithmetic="exact",
                results=results,
                total_mixed_checks=sum(r["mixed_subset_checks"] for r in results),
            ),
            indent=2,
        )
    )


if __name__ == "__main__":
    main()
