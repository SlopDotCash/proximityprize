#!/usr/bin/env python3
"""Check the mixed price, change lattice coordinates, and test Taylor ranks directly."""

import argparse

if __name__ == "__main__":
    argparse.ArgumentParser(description=__doc__).parse_args()

import itertools
from functools import cache
from math import comb
from random import Random

import probe_mca_interval_rank as a
import probe_mca_quarter_mixed as mixed
from probe_mca_capped_rank import brion
from probe_mca_quarter_mixed import (
    A,
    D,
    H,
    L,
    V,
    W,
    critical,
    fee,
    hi,
    k,
    n,
    q,
    uniform,
)

assert __debug__


@cache
def sizes(w, l, v, h, u, b, r):
    box = [(0, w), (0, w // 2), (0, l), (0, v), (0, h)]
    base = [
        ((1, 2, 3, 0, 0, 0), w),
        ((1, 1, 1, 1, 0, 0), v),
        ((1, 1, 1, 1, 1, 0), h),
        ((0, 1, 2, 0, 0, 0), u),
        ((0, 1, 1, 0, 0, 0), b),
        ((0, 2, 3, 0, 0, 0), r),
    ]
    return brion(box + [(0, 0)], base, [], k=103), brion(
        box + [(1, v)], base + [((-1, -1, -1, -1, 0, 1), 0)], [], k=103
    )


@cache
def local(t, w, l, v, h, u, b, r):
    if t <= 0:
        return 0
    assert v is None
    out = 0
    for bit in [0, 1]:
        box = [(0, w), (0, (l - bit) // 2), (0, w // 2), (0, t - 1), (0, h), (1, t)]
        base = [
            ((0, 0, 0, 1, 0, 1), t),
            ((1, 3, 2, 0, 0, 0), w),
            ((-1, -2, -1, 1, 1, 0), h - w),
            ((0, 2, 1, 0, 0, 0), u),
            ((0, 1, 1, 0, 0, 0), b),
            ((0, 3, 2, 0, 0, 0), r),
        ]
        sub = [
            ((0, 3, 1, 0, 0, 1), w),
            ((0, 4, 2, 0, 0, 1), w + l),
            ((-3, 9, 6, 0, 0, 4), 3 * w),
            ((-2, 7, 4, 0, 0, 3), 2 * w + l),
            ((-2, 1, 0, 0, 0, 1), l),
            ((-3, 0, 0, 0, 0, 1), 0),
            ((0, 1, 0, -2, 0, 1), l),
            ((0, 0, 0, -3, 0, 1), 0),
        ]
        # d * B <= z-x*ell-y*j for every row.
        for d, x, y, z in [
            (1, 2, 0, u),
            (1, 4, 2, 2 * u),
            (1, 3, 1, u + l),
            (1, 2, 2, 2 * b),
            # (K - j - ell) + (L - ell) subtracts ell twice.
            (1, 2, 1, b + l),
            (1, 3, 2, r - ((r - bit) % 2)),
            (2, 5, 2, r + 2 * l),
            (3, 6, 2, 2 * r),
            (2, 4, 1, r + l),
        ]:
            sub += [
                ((0, x, y, -d, 0, d), z),
                ((-d, x, y, 0, 0, d), z),
                ((-d, 3 * d + x, 2 * d + y, 0, 0, 2 * d), d * w + z),
            ]

        def split(rows, bit=bit):
            return [
                ((a, 2 * c, d, e, f, g), z - bit * c) for (a, c, d, e, f, g), z in rows
            ]

        out += brion(box, split(base), split(sub), k=103)
    return out


def points(C):
    t, W, L, U, K, M = C
    return [(x, y, z) for x, y, z in a.triples(t, W, L, U) if y <= K and 2 * y + z <= M]


def gain(C, r):
    t, W, L, U, K, M = C
    i, j, l = r
    u, e, f, b, k, c = (
        t - i - j - l,
        W - i - 2 * j - 3 * l,
        L - l,
        U - j - 2 * l,
        K - j - l,
        M - 2 * j - 3 * l,
    )
    T = min(u, e)
    B = min(
        2 * b,
        b + f,
        j + b,
        2 * k,
        k + f,
        2 * (c // 2),
        c // 2 + f,
        (2 * c + 2 * j) // 3,
        (c + j + f) // 2,
    )
    return min(
        3 * T,
        2 * T + f,
        (6 * e + 3 * i) // 4,
        (4 * e + 2 * i + f) // 3,
        e + i + f,
        e + i + j,
        T + B,
        (2 * e + i + B) // 2,
    )


def check():
    a.rows = points
    a.gain = gain
    # The previous independent count gave 203 here. The monomial with
    # (s,i,j,ell)=(2,0,0,1) has gain 3, not 4, so it contributes one.
    case = (6, 7, 1, None, 3, 4, 2, 7)
    direct = sum(
        (4 - t) * a.rank((t, 7, 1, 4, 2, 7), 6, q.P) for t in range(4)
    )
    assert gain((3, 7, 1, 4, 2, 7), (0, 0, 1)) == 3
    assert local(*case) == mixed.local(*case) == direct == 204
    rng = Random(545)
    nb = nr = 0
    for width in range(1, 13):
        for idx in range(85):
            t = rng.randrange(1, width + 2)
            C = (
                t,
                width,
                rng.randrange(width // 3 + 1),
                rng.randrange(width + 1),
                rng.randrange(width // 2 + 1),
                rng.randrange(width + 1),
            )
            P = points(C)
            ends = {
                (x - y, y - z, z): y + z + gain(C, (x - y, y - z, z)) for x, y, z in P
            }
            for cutoff in range(width + 1):
                aa = {r for r, end in ends.items() if end >= cutoff}
                bb = a.compress([v for v in P if sum(v) >= cutoff])
                assert aa == bb, (C, cutoff, aa ^ bb)
                nb += 1
            m = rng.randrange(2, 12)
            assert a.rank(C, m, q.P) == a.formula(C, m), C
            nr += 1
    print("bands", nb, "substitution matrices over BLS", nr, flush=True)
    for trial in range(24):
        width = rng.randrange(4, 14)
        m, H, V = rng.randrange(4, 14), 23, rng.randrange(5, 17)
        L, U, K, M = (
            width // 3,
            2 * width // 3,
            width // 2,
            rng.randrange(width // 2, width),
        )
        N = J = R = R2 = 0
        for t in range(H + 1):
            C = t, width, L, U, K, M
            b = len(points(C)) * (H + 1 - t)
            r = a.formula(C, m) * (H + 1 - t)
            R2 += r
            if t <= V:
                N += b
                J += b * t
                R += r
        assert mixed.sizes(width, L, V, H, U, K, M) == (N, J)
        assert mixed.local(m, width, L, V, H, U, K, M) == R
        assert mixed.local(m, width, L, None, H, U, K, M) == R2
        assert local(m, width, L, None, H, U, K, M) == R2
    print("24 small box checks")


if __name__ == "__main__":
    check()
    critical(sizes, local)
    for i in [0, 2]:
        name, order, w, l, h, u, ts = uniform[i]
        v = (order * A - 1) // D
        N, J = q.popz(w, l, v, h, u)
        R = q.rankj(order, w, l, h, u)
        S = N * order * A - D * J - n * R
        if i == 2:
            x, y, z, t = ts[2]
            for j in range(1, min(h // x, w // z, l, u // 2) + 1):
                v1 = min(
                    v - j * y, (order * A - 1 - j * t * D - (j - 1) * (A - D)) // D
                )
                if v1 < 0:
                    break
                S -= (A - D) * q.count(h - j * x, v1, w - j * z, l - j, u - 2 * j)
        print(name, "without M", S, S // (order * N))
        assert S < 0
    a, b, c = hi - 1, 10, 2
    u = (H + a * L, V + b * L, W + L)

    def N(t, shift):
        x, y, z = [t * g - v for g, v in zip((a, b, c), shift)]
        assert x > y > z > 10 and z % 2 == 0

        def count(j):
            r = z - 2 * j
            # first-jet exponent i has 0..r, value degree through y-i-j
            l0, l1 = y - j + 1, 2 * x + 2 - y - j
            return (
                (r + 1) * l0 * l1
                - (l0 + l1) * r * (r + 1) // 2
                + r * (r + 1) * (2 * r + 1) // 6
            ) // 2

        vals = list(map(count, range(5)))
        total = 0
        for d in range(4):
            total += vals[0] * comb(z // 2 + 1, d + 1)
            vals = [r - l for l, r in itertools.pairwise(vals)]
        assert vals == [0]
        return total

    arr = [N(t, (0, 0, 0)) - N(t, u) for t in range(10**10, 10**10 + 6)]
    for i in range(3):
        arr = [r - l for l, r in itertools.pairwise(arr)]
    print("third differences", arr)
    assert len(set(arr)) == 1 and arr[0] * (k + 4) ** 3 == fee(mixed.rows[5])
