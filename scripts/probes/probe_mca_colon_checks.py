#!/usr/bin/env python3
"""Independent sums, quartic determinant and local algebra checks for the colon proof."""

import argparse
from collections import Counter
from fractions import Fraction as F
from functools import cache, reduce
from itertools import combinations_with_replacement, permutations
from math import ceil, comb
from unittest.mock import patch

import probe_mca_colon_ideal as primary
from probe_mca_residual_quotient import rank, source


def summ(n, f):
    # exact sum of a cubic at 0,...,n-1
    if n <= 0:
        return 0
    a, b, c, d = map(f, range(4))
    assert f(4) == 4 * d - 6 * c + 4 * b - a
    return (
        n * a
        + comb(n, 2) * (b - a)
        + comb(n, 3) * (c - 2 * b + a)
        + comb(n, 4) * (d - 3 * c + 3 * b - a)
    )


@cache
def C(q, h, B):
    if q <= 0:
        return 0
    assert q + h <= B

    def term(i):
        k = q - 2 * i
        # sum over l=i..h with constant length k, then l=h+1..h+k-1
        return (
            k * ((h + 1 - i) * (2 * B + 2 - h - i) // 2)
            + (B + 1 - h) * (k * (k - 1) // 2)
            - (k * (k - 1) * (k + 1) // 6)
        )

    answer = summ(min(h + 1, (q + 1) // 2), term)
    assert answer == rank(q, h, B)
    return answer


@cache
def SN(w, h, B):
    # outer variable is V exponent, inner sum over Y degree
    w = F(w)
    z = ceil(2 * w)
    assert z <= B

    def n(i):
        l = z - i
        return l * (2 * B + 3 - i - z) // 2

    def t(i):
        l = z - i
        return (
            (B + 1 - i) * l * (l - 1) // 2 - (l - 1) * l * (2 * l - 1) // 6 + i * n(i)
        )

    m = min(h + 1, z)
    a = summ(m, n)
    answer = a * w - F(summ(m, t), 2)
    assert answer == source(w, h, B)
    return answer, a


def S(*args):
    return SN(*args)[0]


def phi(o, i):
    return max(o - i - 1, int(o > i))


def quartic_lemmas():
    # 4 rows of derivative, 3 original. cancel leading coefficient
    disc = Counter()
    for pi in permutations(range(7)):
        ix = [pi[i] - i + 1 for i in range(4)] + [pi[i + 4] - i for i in range(3)]
        if not all(0 <= i <= 4 for i in ix) or min(ix[:4]) < 1:
            continue
        sign = (-1) ** sum(a > b for i, a in enumerate(pi) for b in pi[i + 1 :])
        assert 4 in ix
        disc[tuple(sorted(ix)[:-1])] += sign * ix[0] * ix[1] * ix[2] * ix[3]
    disc = [i for i in disc if disc[i]]
    assert len(disc) == 16 and all(sum(row) == 12 for row in disc)
    center = [(3,) * 4, (4, 2, 3, 3), (4, 4, 1, 3), (4, 4, 4, 0)]
    for o in range(7):

        def wt(ix, o=o):
            return sum(phi(o, i) for i in ix)

        d = min(map(wt, disc))
        rr = list(map(wt, center))
        assert d == [0, 0, 1, 3, 7, 12, 18][o]
        assert min(rr) == [0, 0, 0, 0, 3, 4, 8][o]
        assert 11 * (o - 4) <= 2 * (d - 7) + min(rr) - 3 and 5 * (o - 4) <= d - 7
        if o >= 3:
            assert min(rr[1:]) >= (1 if o < 5 else 5)
        for c in range(phi(o, 4), 8):
            f = (c == 0 and o >= 3) or o >= 4 + c
            assert 6 * o <= 16 + 8 * c + 2 * o * f
            for e in range(1 + int(o >= 2 and (c != 0 or o == 3))):
                assert 11 * o <= 28 + 9 * c + o * o - e * (o + 1)


def mul(f, g):
    out = {}
    for (a, b), c in f.items():
        for (i, j), d in g.items():
            out[a + i, b + j] = out.get((a + i, b + j), 0) + c * d
    return {k: v for k, v in out.items() if v}


def add(f, g):
    return {
        k: f.get(k, 0) + g.get(k, 0)
        for k in f.keys() | g.keys()
        if f.get(k, 0) + g.get(k, 0)
    }


T = {(1, 0): 1}
U = {(0, 1): 1}


def power(f, r):
    return reduce(mul, [f] * r, {(0, 0): 1})


def ipow(J, r):
    return [reduce(mul, w) for w in combinations_with_replacement(J, r)]


def length(J, p):
    basis = {}
    for N in range(1, 60):
        for f in J:
            for shift in range(N - min(i + j for i, j in f)):
                for k in range(shift + 1):
                    v = {
                        (i + j + shift, i + k): c % p
                        for (i, j), c in f.items()
                        if i + j + shift < N and c % p
                    }
                    while v:
                        a = min(v)
                        if a not in basis:
                            inv = pow(v[a], -1, p)
                            basis[a] = {b: c * inv % p for b, c in v.items()}
                            break
                        scale = v[a]
                        for b, c in basis[a].items():
                            d = (v.get(b, 0) - scale * c) % p
                            if d:
                                v[b] = d
                            else:
                                v.pop(b, None)
        # update all higher columns by rebuilding when precision increases
        if all((N - 1, i) in basis for i in range(N)):
            return N * (N + 1) // 2 - len(basis)
        basis.clear()
        # Next iteration must add old column shifts too (see loop).
    raise AssertionError("no plateau")


def check(A, B, p, r):
    m = min(i + j for i, j in A.keys() | B.keys())
    C = add(mul(T, A), mul(U, B))
    d = min(m + 2, min((i + j for i, j in C), default=100))
    H = add(T, mul({(0, 0): 3}, U))
    J = ([C] if C else []) + [
        mul(f, g) for f in (A, B) for g in (power(T, 2), mul(T, U), power(U, 2))
    ]
    ell = length([A, B], p)
    Jr = ipow(J, r)
    val = length(Jr, p) - length(Jr + [power(H, 3 * r // 2)], p)
    bound = ((4 * ell + 5) * r * r + (4 * ell + 6) * r) // 8
    assert 0 <= val <= bound, (p, r, A, B, val, bound)
    return m, d, ell, val, bound


cases = [
    (U, T),
    ({(0, 1): -1, (2, 0): 1}, T),
    ({(0, 2): -1, (0, 6): 1}, {(1, 1): 1, (3, 0): 1}),
    ({(0, 3): -1, (4, 0): 1}, {(1, 2): 1, (5, 0): 1}),
    ({(0, 4): 1}, {(4, 0): 1}),
    ({(1, 0): 1}, {(0, 5): 1}),
]


def main():
    if not __debug__:
        raise RuntimeError("This verifier requires Python assertions")
    quartic_lemmas()
    with patch.multiple(primary, C=C, S=S, phi=phi):
        primary.main()
    print(
        "checked distinct ranks and sources",
        C.cache_info().currsize,
        SN.cache_info().currsize,
    )
    for p in (101, 65537, 2147483647, 2**127 - 1):
        print(p, [check(A, B, p, r) for r in (2, 4) for A, B in cases])


if __name__ == "__main__":
    argparse.ArgumentParser(description=__doc__, allow_abbrev=False).parse_args()
    main()
