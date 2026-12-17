#!/usr/bin/env python3
"""Exact replay of the constant positive-factor flags at rates 1/8 and 1/16.

Integer and Fraction arithmetic only. The rank is an upper bound, not an
asserted exact matrix rank. A predecessor failure concerns the fixed source
certificate and is not a list-decoding failure witness.
"""

from fractions import Fraction
from math import prod

N = 2**30
P = 52435875175126190479447740508185965837690552500527637822603658699938581184513
ROWS = [
    {
        "row": 1,
        "den": 8,
        "A": 319747889,
        "m": 97,
        "W": 95,
        "V": 230,
        "c": 31,
        "H": [
            230,
            230,
            230,
            230,
            230,
            230,
            230,
            230,
            229,
            229,
            229,
            229,
            229,
            229,
            229,
            229,
            228,
            228,
            228,
            227,
            227,
            226,
            226,
            225,
            223,
            222,
            219,
            216,
            210,
            201,
            193,
            193,
        ],
        "X": 91,
        "surplus": 257179426,
        "k": 134217728,
        "rank": 58973141,
        "source": 63321928241528610,
        "slope": 479895763,
        "high": 1186609993866044905481818730171210090,
        "low": 50264601944513515471529925,
        "budget": 154094875022335601509511051685784972560,
        "floor": 753993936,
    },
    {
        "row": 2,
        "den": 16,
        "A": 212979972,
        "m": 93,
        "W": 110,
        "V": 294,
        "c": 36,
        "H": [
            294,
            294,
            294,
            294,
            294,
            294,
            293,
            293,
            293,
            293,
            293,
            293,
            293,
            293,
            293,
            293,
            292,
            292,
            292,
            292,
            291,
            291,
            291,
            290,
            290,
            289,
            288,
            287,
            285,
            283,
            281,
            276,
            272,
            263,
            251,
            238,
            238,
        ],
        "X": 105,
        "surplus": 615818083,
        "k": 67108864,
        "rank": 76631054,
        "source": 82281968312820579,
        "slope": 918254286,
        "high": 468901705216063649900990317188883938,
        "low": 33570526980475960615283045,
        "budget": 154094589600551646889683475673234995843,
        "floor": 860761853,
    },
]


def triples(w):
    for a in range(w // 3 + 1):
        for j in range((w - 3 * a) // 2 + 1):
            for i in range(w - 3 * a - 2 * j + 1):
                yield i, j, a


def allowance(w, i, j, a):
    z = w - i - 2 * j - 3 * a
    return min(3 * z, z + i + j, (6 * z + 3 * i) // 4)


def strip(m, k, n):
    q = min(n, (m + k - 1) // k)
    return q * m - k * q * (q - 1) // 2


def slice_sum(m, n, d):
    q = min(n, (d + 2) // 3)
    return strip(m, 4, q) + strip(max(0, m - d - q), 1, n - q)


def rank_closed(m, w, xcap, v):
    return sum(
        slice_sum(m, max(0, v + 1 - i - j - a), min(3 * (xcap - i - j - a), allowance(w, i, j, a)))
        for i, j, a in triples(w)
        if i + j + a <= xcap
    )


def rank_direct(m, w, xcap, v):
    return sum(
        max(
            0,
            m
            - (t - i - j - a)
            - min(3 * (t - i - j - a), 3 * (xcap - i - j - a), allowance(w, i, j, a)),
        )
        for t in range(v + 1)
        for i, j, a in triples(w)
        if i + j + a <= min(t, xcap)
    )


def replay(r):
    k, A, m, w, v, xcap, hs = [r[z] for z in ("k", "A", "m", "W", "V", "X", "H")]
    assert 4 <= k <= A <= N and N == r["den"] * k
    assert v <= 320 and w + 1 < 216 and len(hs) == w // 3 + 1
    assert hs == sorted(hs, reverse=True) and hs[0] == v
    assert m * A > (k - 1) * v
    rank = rank_closed(m, w, xcap, v)
    assert rank == rank_direct(m, w, xcap, v) == r["rank"]
    source = slope = 0
    for t in range(v + 1):
        cap = max(a for a, h in enumerate(hs) if t <= h)
        assert all(t <= hs[a] for a in range(cap + 1))
        cnt = sum(i + j + a <= min(t, xcap) and a <= cap for i, j, a in triples(w))
        source += cnt * (m * A - (k - 1) * t)
        slope += m * cnt
    # Reverse the sum and use the arithmetic progression in total degree.
    other = sum(
        (hs[a] + 1 - i - j - a) * m * A
        - (k - 1) * (hs[a] + i + j + a) * (hs[a] + 1 - i - j - a) // 2
        for i, j, a in triples(w)
        if i + j + a <= xcap
    )
    assert source == other == r["source"] and slope == r["slope"]
    assert source > N * rank >= source - slope
    high = sum((h - a) * (1 + 2 * k * (h - a - 1)) ** 3 for a, h in enumerate(hs[:-1]))
    low = sum(t * (1 + 2 * k * max(0, t - 1)) ** 2 for t in range(v + 1))
    q = prod(Fraction(N - k + j, A - k + j) for j in range(1, 4)) * high
    q += prod(Fraction(N - k + j, A - k + j) for j in range(1, 3)) * low
    num = (N - k + 1) * (N - k + 2) * ((N - k + 3) * high + (A - k + 3) * low)
    den = (A - k + 1) * (A - k + 2) * (A - k + 3)
    assert q == Fraction(num, den) and high == r["high"] and low == r["low"]
    assert (num + den - 1) // den == r["budget"] <= P // 2**128
    assert N - A + 1 == r["floor"]
    old = {8: 753993260, 16: 860761411}[r["den"]]
    print(
        f"1/{r['den']}: floor={r['floor']}, gain={r['floor'] - old}, "
        f"rank={rank}, source={source}, surplus={source - N * rank}, "
        f"predecessor_deficit={N * rank - source + slope}, budget={r['budget']}"
    )


def main():
    if not __debug__:
        raise RuntimeError("Run with assertions enabled")
    for r in ROWS:
        replay(r)
    # Includes zero contact, empty slices, caps below/above weight and degree,
    # and both branches of each truncated arithmetic progression.
    for m in range(7):
        for w in range(8):
            for xcap in range(9):
                for v in range(9):
                    assert rank_closed(m, w, xcap, v) == rank_direct(m, w, xcap, v)
    print("Independent rank/source/charge sums and 4536 boundary tests: PASS")


if __name__ == "__main__":
    main()
