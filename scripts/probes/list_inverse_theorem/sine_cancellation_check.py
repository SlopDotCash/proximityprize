#!/usr/bin/env python3
"""Check two facts used in the reformulation of Lemma P.
(1) For 2n a power of two and integers m_1..m_6: sum_l sin(pi m_l / n) = 0 exactly (in Q(zeta_2n)) iff the nonzero
    terms cancel in pairs (m = -m' or m = m' + n mod 2n).  Exact test: the 12-term sum of omega^{m_l} + omega^{n-m_l}
    reduced mod X^n + 1.
(2) Three disjoint pairs {u_i, v_i} of mu_n lie on one Moebius involution iff
    sum_cyc cos(pi D_i/n) sin(pi (S_j - S_k)/n) = 0, with S = j1 + j2, D = j1 - j2 (exponents of zeta_n);
    compared with the exact determinant test of pnd_char0.c on all triples of disjoint pairs for n = 16."""

import argparse

if __name__ == "__main__":
    argparse.ArgumentParser(description=__doc__, allow_abbrev=False).parse_args()
import random, math
from itertools import combinations
def exact_zero_sines(ms, n):
    # sum_l (w^{m_l} - w^{-m_l})/(2i) = 0  <=>  sum_l w^{m_l} + w^{n - m_l} = 0 with w = zeta_{2n}
    N2 = 2 * n
    coef = [0] * n
    for m in ms:
        for e in (m % N2, (n - m) % N2):
            if e >= n: coef[e - n] -= 1
            else: coef[e] += 1
    return all(c == 0 for c in coef)
def pair_cancel(ms, n):
    N2 = 2 * n
    rest = [m % N2 for m in ms if m % n != 0]
    def rec(lst):
        if not lst: return True
        a = lst[0]
        for i in range(1, len(lst)):
            b = lst[i]
            if (a + b) % N2 == 0 or (a - b - n) % N2 == 0:
                if rec(lst[1:i] + lst[i + 1:]): return True
        return False
    return rec(rest)
rng = random.Random(1)
bad = 0; zeros = 0
for n in [8, 16, 32, 64]:
    for _ in range(20000):
        ms = [rng.randrange(2 * n) for _ in range(6)]
        if rng.random() < 0.5:   # plant cancelling pairs
            ms[1] = (-ms[0]) % (2 * n); ms[3] = (ms[2] + n) % (2 * n)
        a, b = exact_zero_sines(ms, n), pair_cancel(ms, n)
        zeros += a
        bad += (a != b)
print(f"(1) sine-cancellation criterion: {bad} disagreements in 80000 trials ({zeros} vanishing sums)")
# (2) involution criterion vs exact determinant, n = 16
n = 16
def det_zero(a, b, c, d, x, y):
    h = n // 2; coef = [0] * h
    ab, cd, xy = a + b, c + d, x + y
    for e, s in [(ab + x, 1), (ab + y, 1), (ab + c, -1), (ab + d, -1), (a + cd, 1), (b + cd, 1), (a + xy, -1),
                 (b + xy, -1), (c + xy, 1), (d + xy, 1), (x + cd, -1), (y + cd, -1)]:
        e %= n
        if e >= h: e -= h; s = -s
        coef[e] += s
    return all(t == 0 for t in coef)
def sine_test(P):
    terms = []
    for (i, j, k) in [(0, 1, 2), (1, 2, 0), (2, 0, 1)]:
        (u1, v1), (u2, v2), (u3, v3) = P[i], P[j], P[k]
        D = u1 - v1; A = (u2 + v2) - (u3 + v3)
        terms += [A + D, A - D]
    return exact_zero_sines(terms, n)
pairs = list(combinations(range(n), 2))
bad2 = tot = 0
for P1 in pairs:
    if P1[0] != 0: continue
    for P2 in pairs:
        if set(P2) & set(P1): continue
        for P3 in pairs:
            if P3 <= P2 or set(P3) & (set(P1) | set(P2)): continue
            tot += 1
            a = det_zero(P1[0], P1[1], P2[0], P2[1], P3[0], P3[1])
            b = sine_test([P1, P2, P3])
            bad2 += (a != b)
print(f"(2) involution criterion: {bad2} disagreements among {tot} triples of disjoint pairs (n = 16)")
