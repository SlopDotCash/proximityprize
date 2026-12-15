"""Independent checks of packet ranks and comparison, using small actual matrices and exact sums."""

import argparse
from fractions import Fraction as F
from itertools import pairwise
from math import ceil, comb

import probe_mca_residual_quotient as b
from probe_mca_packet_projection import cases, packet

assert __debug__


def insert(basis, v, p):
    while v:
        i = max(v)
        if i not in basis:
            k = pow(v[i], -1, p)
            basis[i] = {j: a * k % p for j, a in v.items()}
            return
        k = v[i]
        for j, a in basis[i].items():
            y = (v.get(j, 0) - k * a) % p
            if y:
                v[j] = y
            else:
                v.pop(j, None)


def layers(q, h):
    return sum(
        max(0, min(t, h, (q - max(0, t - h) - 1) // 2) + 1)
        * (q - max(0, t - h) - min(t, h, (q - max(0, t - h) - 1) // 2))
        for t in range(q + h)
    )


def matrices(p, q, h, m):
    # Direct substitution V=z+Tw, q truncated. Encode each coordinate T^a z^(t-i) w^i by (a-i,t,i).
    # Scalar-free calculation. g = (TV-U)(U+T)^(m-1) + U^(m+1) V + T^(m+1).
    def col(d, a, v):
        return {
            (d, a + v, i): comb(v, i) % p
            for i in range(min(q - d, v + 1))
            if comb(v, i) % p
        }

    def mult(d, a, v):
        u = {}

        def add(d, a, v, k):
            for ix, x in col(d, a, v).items():
                u[ix] = (u.get(ix, 0) + k * x) % p

        for l in range(m):
            add(d + m, a + l, v + 1, comb(m - 1, l))
            add(d + m, a + l + 1, v, -comb(m - 1, l))
        add(d + m + 1, a + m + 1, v + 1, 1)
        add(d + m + 1, a, v, 1)
        return {i: y for i, y in u.items() if y}

    ordinary = {}
    for d in range(q):
        for a in range(d + 1):
            for v in range(h + 1):
                insert(ordinary, col(d, a, v), p)
    assert len(ordinary) == layers(q, h)
    products = {}
    for d in range(q - m - 1):
        for a in range(d + 1):
            for v in range(h):
                insert(products, mult(d, a, v), p)
    assert len(products) == layers(q - m - 1, h - 1)
    A, L = packet(q, h, m + 1)
    before = len(ordinary)
    H = h - ceil(q / 2)
    for d in range(m, (q - 1) // 2 + 1):
        if (m - 1) * H - m * (m - 1) // 2 - m * (q - 2 * d - 1) <= 0:
            continue
        for a in range(d - m + 1, q - d - 1):
            for v in range(d - m + H - a):
                u = mult(d - m, a, v)
                insert(products, u.copy(), p)
                insert(ordinary, u, p)
    assert len(products) == layers(q - m - 1, h - 1) + A
    assert len(ordinary) - before <= L
    print(
        "matrix p q h m",
        p,
        q,
        h,
        m,
        "extra",
        A,
        "leak actual/bound",
        len(ordinary) - before,
        L,
    )


# For production dimensions independently sum homogeneous jets using polynomial segments.
# The local contribution for each t and fixed parity is cubic between breaks at h,
# floor(q/2), q-h and q+h. The source is cubic up to h and quadratic after.
def piece(f, lo, hi, step):
    n = len(range(lo, hi, step))
    if n <= 5:
        return sum(f(i) for i in range(lo, hi, step))
    a = [f(lo + i * step) for i in range(5)]
    result = 0
    for k in range(4):
        result += comb(n, k + 1) * a[0]
        a = [y - x for x, y in pairwise(a)]
    assert a == [0]
    return result


def rank(q, h, B):
    def layer(t):
        shift = max(0, t - h)
        length = min(t + 1, h + 1, (q - shift + 1) // 2)
        return length * (q - shift - length + 1) * (B + 1 - t)

    cuts = sorted({0, h, q // 2, q - h, q + h})
    val = sum(piece(layer, x + e, y, 2) for x, y in pairwise(cuts) for e in (0, 1))
    assert val == b.rank(q, h, B)
    return val


def source(w, h, B, count=False):
    def layer(t):
        return (1 + min(t, h)) * (B + 1 - t) * (1 if count else w - F(t, 2))

    n = ceil(2 * w)
    assert n > h
    val = piece(layer, 0, h, 1) + piece(layer, h, n, 1)
    assert val == (b.count if count else b.source)(w, h, B)
    return val


def comparison(row):
    sr, r, h, t, B, *_ = row
    s = F(sr)
    W = s * r + F(5 * t, 2)
    D = {}
    for o in (4, 5):
        q = r + (o - 1) * t
        H = h - (q + 1) // 2
        # Direct cardinalities using diagonals and the parity of q.
        m = o - 1
        l0 = 1 - q % 2
        Lmax = ((m - 1) * H - m * (m - 1) // 2 - 1) // m
        n = (Lmax - l0) // 2 + 1

        def pairs(k, y):
            return comb(y, 2) - comb(y - k, 2)

        extra = sum(pairs(l0 + 2 * i + m - 1, H) for i in range(n))
        loss = sum(pairs(l0 + 2 * i, H + 1) for i in range(n))
        assert (extra, loss) == packet(q, h, o)
        D[o] = (B - h + 1) * (extra - loss) - 200 * extra
    for j in (0, 1, 6, 87, 200):
        K = source(W, h, B, True) - source(W - 3, h - 1, B - j, True)
        N = source(s * r - F(7, 2), h - 1, B - j, True)
        cost = {}
        for o in range(8):
            for e in range(1 + (o >= 2)):
                q = r + (o - e) * t
                cost[o, e] = rank(q, h, B) - rank(q - o, h - 1, B - j) - e * D.get(o, 0)
        U = F(cost[5, 1] - cost[4, 1], 8)
        assert all(
            v <= cost[4, 1] + U * (o * o - e * (o + 1) - 11)
            for (o, e), v in cost.items()
        )
        assert U > t * K > 0 and N + t * K > 11 * U
        gap = (
            source(W, h, B)
            - source(W - 3, h - 1, B - j)
            - F(cost[5, 1] + cost[4, 1], 2)
            - 18 * h * t * (6 * t + 2)
        )
        assert gap > 0
        print("s,j,net", sr, j, gap)


if __name__ == "__main__":
    argparse.ArgumentParser(description=__doc__, allow_abbrev=False).parse_args()
    if not __debug__:
        raise SystemExit("Run with assertions enabled")
    for p in (2, 17, 2147483647):
        for m in (3, 4):
            for q in (17, 18):
                matrices(p, q, 17, m)
    for row in cases:
        comparison(row)
