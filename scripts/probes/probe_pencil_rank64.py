#!/usr/bin/env python3
"""Exact dual check for the 40-row rank test on the 64th roots of unity."""
# SPDX-License-Identifier: MIT OR Apache-2.0

from argparse import ArgumentParser
from functools import lru_cache
from itertools import product
import json
from math import isqrt
from pathlib import Path

N, Q, R, WIDTH = 64, 20, 40, 7
UNIT = 1 << 24
BITS = 320
S = 1 << BITS


def pair(n):
    return n * (n - 1) // 2


def words(n, head=(), colors=0):
    """Words up to permutations of the three nonzero colors."""
    if len(head) == n:
        yield head
    else:
        for j in range(min(colors + 1, 3) + 1):
            yield from words(n, head + (j,), max(colors, j))


def canonical(w):
    d = {0: 0}
    return tuple(d.setdefault(i, len(d)) for i in w)


def log_lo(n):
    """Integer lower bound for UNIT * log2(n), within two units."""
    assert n > 0
    b = n.bit_length() - 1
    one = 1 << 104
    x = (n * one) >> b
    value = b
    for _ in range(24):
        x = (x * x) >> 104
        carry = x >= 2 * one
        x >>= carry
        value = 2 * value + carry
    return value


def log_hi(n):
    return log_lo(n) + 2


def gram_coefficients(weights):
    """Approximate by multiples of 2^-320, keeping a rigorous error allowance below."""
    assert len(weights) == Q // 2 and min(weights) > 0
    assert 2 * sum(weights) == 1000 * Q
    # S times twice the cosine at pi/64 by five half-angle operations.
    t = 0
    for _ in range(5):
        t = isqrt(2 * S * S + t * S)
    cos = [2 * S, t]
    for _ in range(2, 33):
        cos.append((cos[-1] * t) // S - cos[-2])

    def twice(k):
        r = k % 128
        r = min(r, 128 - r)
        return cos[r] if r <= 32 else -cos[64 - r]

    return [sum(w * twice((Q - 1 - 2 * j) * d)
                for j, w in enumerate(weights)) // (1000 * Q)
            for d in range(WIDTH)]


def bareiss(a):
    if not a:
        return 1
    prev = 1
    for r in range(len(a) - 1):
        pivot = a[r][r]
        assert pivot > 0
        for i in range(r + 1, len(a)):
            for j in range(i, len(a)):
                q, u = divmod(pivot * a[i][j] - a[i][r] * a[r][j], prev)
                assert u == 0
                a[i][j] = a[j][i] = q
        prev = pivot
    return a[-1][-1]


def word_certificate(cert):
    gram = gram_coefficients(cert["weights"])
    flow = dict(zip(words(6), cert["flow"], strict=True))
    trip = dict(zip(words(3), cert["triples"], strict=True))

    @lru_cache(None)
    def logs(w):
        if not w:
            return 0, 0
        points = [i for i, col in enumerate(w) if col]
        n = len(points)
        if not n:
            return 0, 0
        a = [[gram[abs(i-j)] if w[i] == w[j] else (-gram[abs(i-j)]) // 2
              for i in points] for j in points]
        det = bareiss(a)
        # At most seven rows. Each entry has error at most 2^60/S.
        # By the determinant expansion the total error is at most 2^82/S.
        slack = (1 << 82) * S ** (n - 1)
        assert det > slack
        return (log_lo(det - slack) - n * BITS * UNIT,
                log_hi(det + slack) - n * BITS * UNIT)

    def lower(w):
        def gain(t):
            return logs(canonical(t[:-1]))[0] - logs(canonical(t))[1]
        return sum(gain(w[-k:]) for k in range(1, WIDTH)) + (N-WIDTH+1) * gain(w)

    def check(w):
        loss = (lower(w) + lower(canonical(w[::-1]))) // (4*N)
        offer = cert["constant"] + cert["occupied"] * bool(w[0])
        offer += flow[canonical(w[:-1])] - flow[canonical(w[1:])]
        offer += trip[canonical(w[:3])] - trip[canonical(w[::3])]
        for d in range(1, WIDTH):
            if w[0] and w[d]:
                offer += cert["P"][d-1] + cert["C"][d-1] * (w[0] == w[d])
        return loss - offer

    gaps = [check(w) for w in words(WIDTH)]
    assert len(gaps) == 2795
    print("Local words checked", len(gaps), "minimum rounding correction", min(gaps))
    return N * (cert["constant"] + min(gaps)) + R * cert["occupied"]


def valuation_cost(s):
    """Minimum sum of two pair counts respecting both fixed colors."""
    n = sum(s)
    def split(a, b):
        d = max(n // 2, a, b)
        return pair(d) + pair(n - d)
    a, b, c = s
    return split(a, b) + split(b, c) + split(a, c)


def triples(cap):
    for a in range(min(15, cap) + 1):
        for b in range(min(a, cap-a) + 1):
            for c in range(min(b, cap-a-b) + 1):
                yield a, b, c


def same(s):
    return sum(pair(x) for x in s)


def grouped(vec):
    """Coefficients of the pair-count differences, scaled by 96."""
    assert len(vec) == WIDTH - 1
    out = [0] * 6
    for d, z in enumerate(vec, 1):
        h = d & -d
        out[h.bit_length() - 1] += 6 * h * z
    return out


def vandermonde_cost(r):
    return sum((i-j) & -(i-j) for i in range(r) for j in range(i))


def top_lower_bound(sizes, mix, shift):
    """Dyadic valuation numerator with the parity split imposed separately."""
    tab = [2 * (vandermonde_cost(l) + vandermonde_cost(Q-l)) + l * (Q-l)
           for l in range(Q+1)]
    best = None
    for counts in product(*(range(d+1) for d in sizes)):
        v = sum(counts)
        if max(v, R-v) > N//2:
            continue
        # Assign color m to the two sides. Colors u and w are fixed.
        def forced(m):
            u, w = (m+1) % 3, (m+2) % 3
            return min(tab[a]+tab[v-a] for a in range(counts[u], counts[u]+counts[m]+1)
                       if a <= Q and v-a <= Q and sizes[u]-counts[u] <= Q-a
                       and sizes[w]-counts[w] <= Q-v+a)
        h = 3 * mix * max(forced(m) for m in range(3))
        h += 96 * shift[0] * v * (R-v)
        h += 96 * shift[1] * sum(x * (d-x) for x, d in zip(counts, sizes))
        if best is None or h < best:
            best = h
    return best


def global_certificate(cert, base):
    a, b = grouped(cert["P"]), grouped(cert["C"])
    mix = cert["lam"]
    a[0] -= 96 * cert["shift"][0]
    b[0] -= 96 * cert["shift"][1]
    assert 0 <= mix <= UNIT
    total = 96 * base + a[0] * pair(R) + 3 * (UNIT-mix) * 2 * pair(Q)
    for j in range(1, 6):
        slope = cert["level"][j-1]
        t = 1 << j
        def per_class(s):
            return ((a[j]-a[j-1]) * pair(sum(s)) + (b[j]-b[j-1]) * same(s)
                    + (UNIT-mix) * (t//2) * valuation_cost(s) - 96 * slope * sum(s))
        low = min(per_class(s) for s in triples(N // t))
        total += t * low + 96 * slope * R
    bottom = min(b[0] * same(s) + top_lower_bound(s, mix, cert["shift"])
                 for s in triples(R) if sum(s) == R)
    return total + bottom


def main():
    ArgumentParser(description=__doc__, allow_abbrev=False).parse_args()
    if not __debug__:
        raise SystemExit("Use Python without -O.")
    cert = json.loads(Path(__file__).with_name("pencil_rank64_dual.json").read_text(encoding="utf-8"))
    assert cert["scale"] == UNIT
    base = word_certificate(cert)
    discount = global_certificate(cert, base)
    # q * log_2(2q/sqrt(3)) minus the log of the product of the symmetric weights.
    bound = Q * log_hi(2*Q) - (Q//2) * log_lo(3)
    bound -= 2 * sum(log_lo(a) - log_hi(1000) for a in cert["weights"])
    quota = 96 * UNIT * 5 * 158 // 16
    h = 96 * bound - discount
    print("Height numerator", h, "strict threshold", quota, "denominator", 96 * UNIT)
    print("Margin in numerator units", quota-h)
    assert h < quota
    print("Rank drop transferred.")


if __name__ == "__main__":
    main()
