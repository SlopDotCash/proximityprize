#!/usr/bin/env python3
"""Lane 18: cross-check of the chord-triple classification and of IL_3 against OEIS A146212
(number of intersection points of all lines through two vertices of a regular n-gon).

If every point other than the centre and off the circle lies on at most three chords (IL_3), then
    a(n) = n + 1 + N_pairs(n) - 2 O(n),
where N_pairs = 3 C(n,4) - (n/2)[C(n/2,2) + C(n/2-1,2)] - C(n/2,2) counts unordered pairs of
disjoint, non-parallel chords that are not both diameters, and O(n) is the number of concurrent
triples of the classification that are neither parallel (P) nor three diameters (D).  From the
family counts of s16_l18_polygon_concurrency.py / s16_l18_families_n64.py,
    O(n) = (n/6) * (#T + #M + #M+T with a vertex at 1) = 16, 544, 6720, 64640 (n = 8, 16, 32, 64),
which is n (7 n^2 - 72 n + 176) / 24 at these four values (a fit, not a proof for larger n).

The script (1) counts the intersection points directly (coordinates modulo a 61-bit prime), and
(2) compares with the formula and with the OEIS b-file values quoted below.
"""
from math import comb

OEIS = {8: 145, 16: 3969, 32: 90753, 64: 1745665}      # A146212 b-file
O_FAMILIES = {8: (0, 0, 12), 16: (96, 72, 36), 32: (672, 504, 84), 64: (3360, 2520, 180)}

def is_prime(m):
    if m < 2: return False
    for q in (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37):
        if m % q == 0: return m == q
    d, s = m - 1, 0
    while d % 2 == 0: d //= 2; s += 1
    for a in (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37):
        x = pow(a, d, m)
        if x in (1, m - 1): continue
        for _ in range(s - 1):
            x = x * x % m
            if x == m - 1: break
        else:
            return False
    return True

def brute(n):
    p = (1 << 61) - ((1 << 61) % n) + 1
    while not is_prime(p): p -= n
    g = 2
    while True:
        z = pow(g, (p - 1) // n, p)
        if pow(z, n // 2, p) == p - 1: break
        g += 1
    mu = [pow(z, i, p) for i in range(n)]
    lines = [(i, j) for i in range(n) for j in range(i + 1, n)]
    pts = set()
    for x in range(len(lines)):
        a, b = lines[x]
        s1 = (mu[a] + mu[b]) % p; A1 = mu[(a + b) % n]
        for y in range(x + 1, len(lines)):
            c, d = lines[y]
            A2 = mu[(c + d) % n]
            if A1 == A2: continue                      # parallel
            w = (s1 - mu[c] - mu[d]) * pow(A1 - A2, -1, p) % p
            pts.add(((s1 - A1 * w) % p, w))
    return len(pts)

for n in (8, 16, 32, 64):
    T, M, MT = O_FAMILIES[n]
    O = n * (T + M + MT) // 6
    Npairs = 3 * comb(n, 4) - (n // 2) * (comb(n // 2, 2) + comb(n // 2 - 1, 2)) - comb(n // 2, 2)
    formula = n + 1 + Npairs - 2 * O
    b = brute(n) if n <= 32 else None
    print(f"n = {n}: O(n) = {O} (closed form {n * (7 * n * n - 72 * n + 176) // 24}), "
          f"N_pairs = {Npairs}, formula = {formula}, direct count = {b}, OEIS A146212 = {OEIS[n]}, "
          f"match = {formula == OEIS[n] and (b is None or b == formula)}")
