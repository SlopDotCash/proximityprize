"""Exact degree-six comparisons for mca-packet-projection.md."""

import argparse
from fractions import Fraction as F
from math import ceil

import probe_mca_residual_quotient as b


def packet(q, h, o, verbose=False):
    H = h - (q + 1) // 2
    m = o - 1
    added = lost = 0
    for d in range((q - 1) // 2, 0, -1):
        L = q - 2 * d - 1
        J = L + m - 1
        if (m - 1) * H - m * (m - 1) // 2 - m * L <= 0:
            break
        assert d >= m and 0 <= L < J < H
        a = J * H - J * (J + 1) // 2
        b = L * (H + 1) - L * (L + 1) // 2
        assert a - b == (m - 1) * H - m * (m - 1) // 2 - m * L
        added += a
        lost += b
    if verbose:
        print("q H o d_min added lost gain", q, H, o, d + 1, added, lost, added - lost)
    return added, lost


def discount(q, h, o, B):
    a, b = packet(q, h, o)
    return (B + 1 - h - 200) * a - (B + 1 - h) * b


# s,r,h,t,B,d,j,log2(characteristic factor),log2(label budget at n=2^30)
cases = [
    (".702444", 18850, 10034, 259, 300000000, 80000, 303000000, 34, 50),
    (".7024332", 1000000, 532308, 13796, 2**40, 4200000, 2**40 + 110000000, 46, 67),
    (".70243305", 3000000, 1596922, 41389, 2**44, 12500000, 2**44 + 320000000, 49, 73),
]


def verify(row):
    sr, r, h, t, B, d, J, c, bits = row
    original = b.s
    s = b.s = F(sr)
    n = 2**30
    print("\nprofile", row, "A", ceil(n * s), "first failure >=", n - ceil(n * s) + 1)
    assert F(".7") < s < F(".703") and 2 * (r * s - F(7, 2)) > h + 6
    assert 2 * (r * s + 3 * t) < B - 200 and r + 7 * t + h < B - 200
    for rp, hp, jp in [(16, 3, 2200), (22, 7, 200)]:
        g = b.source(rp * s, hp, jp) - b.rank(rp, hp, jp)
        assert g > 0
        print("primary", rp, g)
    b.discriminant()
    b.small_value_degree()
    b.quartic()
    b.large_linear()
    b.higher()
    W = r * s + F(5 * t, 2)
    bonus = {}
    for o in (4, 5):
        q = r + (o - 1) * t
        packet(q, h, o, True)
        assert B >= h + 200
        bonus[o] = discount(q, h, o, B)
        print("discount", bonus[o])
        assert bonus[o] > 0
    for j in (0, 200):

        def cost(o, e, j=j):
            q = r + t * (o - e)
            return b.rank(q, h, B) - b.rank(q - o, h - 1, B - j) - e * bonus.get(o, 0)

        base = cost(4, 1)
        U = F(cost(5, 1) - base, 8)
        chord = min(
            base + U * (o * o - e * (o + 1) - 11) - cost(o, e)
            for o in range(8)
            for e in range(1 + (o >= 2))
            if not (e and o in (4, 5))
        )
        K = b.count(W, h, B) - b.count(W - 3, h - 1, B - j)
        N = b.count(s * r - F(7, 2), h - 1, B - j)
        loss = 6 * h * (6 * t + 2) * 3 * t
        gap = b.source(W, h, B) - b.source(W - 3, h - 1, B - j) - base - 4 * U - loss
        print("j", j, "gap", gap, "no packet", gap - F(sum(bonus.values()), 2))
        print("chord, U-tK, N+tK-11U", chord, U - t * K, N + t * K - 11 * U)
        assert min(chord, K, U - t * K, N + t * K - 11 * U, gap) > 0
        if j == 0:
            assert gap < F(sum(bonus.values()), 2)
    assert (
        int(32 * s) == 22
        and int(44 * s) == 30
        and 7 * 22 + 3 * 30 <= 250
        and 7 * 2200 + 3 * 200 <= 16000
    )
    assert int(2 * (r * s + 3 * t)) + 5 * h <= d and B + 199 * h <= J
    assert 2 * d * (d - 1) < 2**c and d >= 80000 and J >= 303000000
    assert int(40000 * s) + 4 * 5800 <= 80000 and b.H + 199 * 5800 <= 303000000
    assert int(4000 * s) + 21 * 1100 <= 80000 and b.H + 199 * 1100 <= 303000000
    assert 3 * int(4000 * s) + 21 * 500 <= 20000 and 3 * b.H + 199 * 500 <= 901000000
    assert 10 * (d - 1) * J >= 10 * 19999 * 901000000
    a = 30 * 10 * 249 * 16000 + 30 * (d - 1) * J + 27600
    l = 30 * 250 + 3 * d + 13802
    assert a + l * n < 2**bits
    # quadratic bound through n0, affine thereafter. M<=p for p<=2^c*n
    z = max(35, c)
    n0 = (2**z - 25000001) // 561600
    assert 561600 * n0 + 25000000 < 2**z and a < (2**z - l) * n0
    print(
        "affine", a, l, "labels at n", a + l * n, "universal exponent", z, "split", n0
    )
    b.s = original


if __name__ == "__main__":
    argparse.ArgumentParser(description=__doc__, allow_abbrev=False).parse_args()
    if not __debug__:
        raise SystemExit("Run with assertions enabled")
    for case in cases:
        verify(case)
