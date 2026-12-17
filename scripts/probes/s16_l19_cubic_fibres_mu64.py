#!/usr/bin/env python3
"""Lane 19 audit: independent count of full fibres of cubic maps on mu_64.

Claim audited (commit 363f5424c7, pp26-secants.md): in characteristic zero a
rational function of degree three has at most three full fibres (three
distinct sites each) inside a coset of mu_64, and three are attained.

Method, sharing no code with the audited probe.  Two full fibres T1, T2 are
the zero sets of cubic locators L1, L2, and every further full fibre is a
set of three sites on which L1/L2 takes one value.  The group mu_64 acts on
fibres, so T1 may be taken through the site 1.  For every such T1 and every
triple T2 disjoint from it, the 58 ratios L1(h)/L2(h) are computed and the
values taken at least three times are counted.  A fourth full fibre would be
a second such value in the same row.

The computation is done modulo a prime p = 1 (mod 64) near 2^31.  Reduction
at a completely split prime maps a characteristic-zero configuration to one
modulo p, so "no row with two repeated values modulo p" implies the same in
characteristic zero.  (It says nothing about other positive characteristics.)

Usage: python3 s16_l19_cubic_fibres_mu64.py [p]
"""
import itertools
import sys
import numpy as np

N = 64


def is_prime(m):
    if m < 2:
        return False
    for q in (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37):
        if m % q == 0:
            return m == q
    d, s = m - 1, 0
    while d % 2 == 0:
        d //= 2
        s += 1
    for a in (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37):
        x = pow(a, d, m)
        if x in (1, m - 1):
            continue
        for _ in range(s - 1):
            x = x * x % m
            if x == m - 1:
                break
        else:
            return False
    return True


def run(p):
    g = next(z for z in (pow(a, (p - 1) // N, p) for a in range(2, 200)) if pow(z, N // 2, p) == p - 1)
    xs = [pow(g, j, p) for j in range(N)]
    inv = np.zeros((N, N), dtype=np.uint64)          # inv[h, a] = 1/(x_h - x_a)
    dif = np.zeros((N, N), dtype=np.uint64)
    for h in range(N):
        for a in range(N):
            if h != a:
                dif[h, a] = (xs[h] - xs[a]) % p
                inv[h, a] = pow((xs[h] - xs[a]) % p, -1, p)
    P = np.uint64(p)
    rows_three = rows_four = rows_total = 0
    best = 0
    example = None
    sentinel = np.arange(N, dtype=np.uint64) + P     # distinct, never a residue
    for b, c in itertools.combinations(range(1, N), 2):
        t1 = (0, b, c)
        l1 = dif[:, 0] * dif[:, b] % P * dif[:, c] % P
        rest = [j for j in range(N) if j not in t1]
        t2 = np.array(list(itertools.combinations(rest, 3)), dtype=np.int64)
        r = inv[:, t2[:, 0]].T * inv[:, t2[:, 1]].T % P * inv[:, t2[:, 2]].T % P
        r = r * l1[None, :] % P
        mask = np.zeros(r.shape, dtype=bool)
        mask[:, list(t1)] = True
        np.put_along_axis(mask, t2, True, axis=1)
        r = np.where(mask, sentinel[None, :], r)
        r.sort(axis=1)
        trip = r[:, 2:] == r[:, :-2]                   # a value taken three times
        quad = (r[:, 3:] == r[:, :-3]).any(axis=1)     # impossible for a cubic
        assert not quad.any()
        extra = trip.sum(axis=1)                       # number of further full fibres
        rows_total += len(t2)
        rows_three += int((extra >= 1).sum())
        rows_four += int((extra >= 2).sum())
        m = int(extra.max())
        if m > best:
            best = m
            i = int(extra.argmax())
            example = (t1, tuple(int(v) for v in t2[i]))
    return rows_total, rows_three, rows_four, best + 2, example


if __name__ == "__main__":
    primes = [int(a) for a in sys.argv[1:]]
    if not primes:
        q = 2 ** 31 - 2 ** 31 % 64 + 1
        found = []
        while len(found) < 2:
            q -= 64
            if is_prime(q):
                found.append(q)
        primes = found
    for p in primes:
        total, three, four, most, ex = run(p)
        print(f"p={p}: pairs (T1 through site 0, T2 disjoint) {total}; with a third full fibre {three}; "
              f"with a fourth {four}; maximum number of full fibres {most}; example {ex}", flush=True)
