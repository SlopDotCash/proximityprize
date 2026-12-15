#!/usr/bin/env python3
"""Replay block counts by direct sums and test multiplication by finite-field elimination."""

import argparse
from functools import cache
from math import ceil, comb
from unittest.mock import patch

import probe_mca_block_intersection as cert
import probe_mca_residual_quotient as rq


@cache
def rank(q, h, B):
    # Sum over homogeneous degrees, using only the finite arithmetic progression in i.
    if q <= 0:
        return 0
    total = 0
    for u in range(min(q + h, B + 1)):
        a = min(h, u)
        terms = min(a + 1, (q - u + a + 1) // 2)
        total += (B + 1 - u) * terms * (q - u + a + 1 - terms)
    return total


@cache
def layers(w, h, B):
    m = ceil(2 * w)
    count = moment = 0
    for u in range(min(B + 1, m)):
        t = (B + 1 - u) * (1 + min(h, u))
        count += t
        moment += u * t
    return count, (2 * w * count - moment) / 2


def rectangle(q, h):
    total = 0
    for d in range(q - h, q):
        for x in range(1, h - d):
            n = q - d
            intersection = min(n, d + x + 1) + min(n, h - x + 1) - n
            ordinary = min(n, d + 1)
            total += intersection - ordinary
    return total


def replay():
    # Replace closed forms in the shared comparisons. Compute each source sum as a
    # rational number, even when the argument happens to be integral.
    with (
        patch.object(rq, "rank", rank),
        patch.object(rq, "count", lambda w, h, B: layers(cert.F(w), h, B)[0]),
        patch.object(rq, "source", lambda w, h, B: layers(cert.F(w), h, B)[1]),
        patch.object(cert, "rectangle", rectangle),
    ):
        cert.main()
    print(
        "summed rank and source cases",
        rank.cache_info().currsize,
        layers.cache_info().currsize,
    )


# Sparse column elimination with coordinates (T exponent, Z exponent, z exponent, z1 exponent).
def reduce_col(base, col, p, insert=False):
    v = {k: y % p for k, y in col.items() if y % p}
    remainder = {}
    while v:
        pivot = min(v)
        if pivot not in base:
            if insert:
                inv = pow(v[pivot], -1, p)
                base[pivot] = {k: y * inv % p for k, y in v.items()}
                return True
            remainder[pivot] = v.pop(pivot)
            continue
        scale = v[pivot]
        for k, y in base[pivot].items():
            a = (v.get(k, 0) - scale * y) % p
            if a:
                v[k] = a
            else:
                v.pop(k, None)
    return False if insert else remainder


def add(base, col, p):
    return reduce_col(base, col, p, True)


def chart(q, d, c, u, b):
    # T^d Z^c z^(u-b) (z+T z1)^b
    return {(d + r, c, u - r, r): comb(b, r) for r in range(min(q - d, b + 1))}


def accumulate(v, col, f):
    for k, y in col.items():
        v[k] = v.get(k, 0) + y * f


def scalar_powers(B, u):
    return range(1 if B is None else B + 1 - u)


def ordinary(q, h, B, p):
    base = {}
    for d in range(q):
        for a in range(d + 1):
            for b in range(h + 1):
                for c in scalar_powers(B, a + b):
                    add(base, chart(q, d, c, a + b, b), p)
    count = sum(
        max(q - u + min(u, h) - 2 * i, 0) * len(scalar_powers(B, u))
        for u in range(q + h)
        for i in range(min(u, h) + 1)
    )
    assert len(base) == count
    return base


def extras(q, h, B):
    for d in range(q - h, q):
        n = q - d
        for i in range(1, n - d):
            for k in range(h - n + 1):
                x = i + k
                u = d + x
                for c in scalar_powers(B, u):
                    v = {}
                    for r in range(i):
                        accumulate(
                            v, chart(q, d, c, u, r + k), (-1) ** (n - r) * comb(n, r)
                        )
                    yield v


def total(q, h, B):
    return (
        sum(
            (q - 2 * d - 1)
            * (h + d + 1 - q)
            * (2 if B is None else 2 * (B + 1) - h - d)
            for d in range(q - h, q // 2)
        )
        // 2
    )


def radial(m, mode):
    # (T power, Z power, z power, V power, coefficient) before V=z+Tz1
    if mode == "drop":
        terms = [(m - 1, 1, 1), (0, 1, -1)]  # leading piece killed at Z=0
    elif mode == "low":
        terms = [(0, 0, 1)]
    else:
        terms = [(i, 0, comb(m - 1, i)) for i in range(m)]
    g = []
    for a, c, v in terms:
        g.extend([(m, c, a, 1, v), (m, c, a + 1, 0, -v)])
    g.extend([(m + 1, 0, m + 1, 1, 1), (m + 1, 0, 0, 0, 1), (m + 2, 0, 0, 1, -1)])
    if mode == "drop":
        # At Z=0 only -T^(m+2)V remains. The order rises and z=z1=0 is a hit.
        g[-3:] = [(m + 1, 1, m, 1, 1), (m + 1, 1, 0, 0, 1), (m + 2, 0, 0, 1, -1)]
    return g


def multiply(q, g, v):
    out = {}
    for (e, C, A, I), value in v.items():
        for t, c, a, b, f in g:
            if e + t >= q:
                continue
            for r in range(min(q - e - t, b + 1)):
                ix = e + t + r, C + c, A + a + b - r, I + r
                out[ix] = out.get(ix, 0) + value * f * comb(b, r)
    return out


def test(q, h, m, p, mode, B=None):
    qi, hi = q - m - 1, h - 1
    g = radial(m, mode)
    j = max(c + a + b for t, c, a, b, v in g)
    Bi = None if B is None else B - j
    assert qi >= hi and (B is None or Bi >= hi)
    O = ordinary(q, h, B, p)
    I = ordinary(qi, hi, Bi, p)
    A, E = list(extras(qi, hi, Bi)), list(extras(q, h, B))
    assert len(A) == total(qi, hi, Bi) and len(E) == total(q, h, B)
    assert all(add(I, v, p) for v in A)
    target = O.copy()
    assert all(add(target, v, p) for v in E)
    images = {}
    union = O.copy()
    for v in I.values():
        gv = multiply(q, g, v)
        assert add(images, gv, p)
        assert not reduce_col(target, gv, p)
        add(union, gv, p)
    leak = len(union) - len(O)
    kept = len(images) - leak
    assert kept >= len(I) - len(E)
    if B is None:
        assert leak == len(E)
    if mode == "drop":
        assert [(t, a, b, v) for t, c, a, b, v in g if c == 0] == [(m + 2, 0, 1, -1)]
        zero = ordinary(q, h, None, p)
        for w in extras(q, h, None):
            add(zero, w, p)
        for v in images.values():
            specialized = {k: y for k, y in v.items() if k[1] == 0}
            assert not reduce_col(zero, specialized, p)
            assert all(k[0] >= m + 2 and k[2] + k[3] > 0 for k in specialized)
    return len(A), len(E), leak, len(A) - leak


def intersections(p):
    checks = 0
    for n in range(1, 13):
        for h in range(n, 14):
            for d in range(n + 2):
                s = h - n + 1
                L = max(0, n - d - 1)
                got = 0
                for x in range(1, h + 1):
                    u = d + x
                    left, right, both, ord0 = {}, {}, {}, {}
                    for b in range(max(h, u) + 1):
                        v = {r: comb(b, r) for r in range(min(b + 1, n))}
                        if b <= u:
                            add(left, v, p)
                        if x <= b <= h:
                            add(right, v, p)
                        if x <= b <= min(h, u):
                            add(ord0, v, p)
                        add(both, v, p)
                    dim = len(left) + len(right) - len(both)
                    assert len(left) - dim == max(0, n - h + x - 1)
                    inc = dim - len(ord0)
                    assert inc == sum(0 <= x - i < s for i in range(1, L + 1))
                    got += inc
                    checks += 1
                assert got == L * s
    return checks


if __name__ == "__main__":
    argparse.ArgumentParser(description=__doc__, allow_abbrev=False).parse_args()
    if not __debug__:
        raise RuntimeError("This verifier requires Python assertions")
    replay()
    for p in (2, 3, 5, 101, 2147483647):
        print("p", p, "blocks", intersections(p))
        for q, h, m, mode, B in [
            (9, 6, 3, "drop", 10),
            (10, 7, 3, "drop", 13),
            (12, 9, 3, "low", None),
            (14, 10, 4, "mix", None),
            (13, 9, 4, "drop", 14),
            (16, 11, 1, "mix", None),
            (16, 12, 4, "low", None),
            (18, 15, 3, "mix", None),
        ]:
            print(
                "q h m mode B",
                q,
                h,
                m,
                mode,
                B,
                "in out leak gain",
                *test(q, h, m, p, mode, B),
            )
