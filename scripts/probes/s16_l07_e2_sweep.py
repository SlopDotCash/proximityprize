#!/usr/bin/env python3
"""Lane 07: exact pair statistics of mu_n in F_p, n = 2^k, sweeping p.

For each n = 2^k (k = 6..12) and primes p = 1 (mod n) spread from p ~ n^2 to p ~ 2^61, compute
exactly (integer arithmetic) the representation function r(c) = #{(x,y) in mu_n^2 : x+y = c} and
  E2  = sum_c r(c)^2              (additive energy; depth-two input of the bilinear chain)
  S2  = sum_c r(c)^{3/2}          (float; the 3/2-moment the bilinear chain actually uses)
  E3  = sum_c r(c)^3              (third moment; Shkredov's 32/13 argument inputs E3 << n^3 log n)
  M   = max_{c != 0} r(c)         (pair concentration)
and report E2/n^2, (E2 - 3n^2 + 2n), S2/n^2, E3/n^3, M.
Characteristic-zero value: for 2-power roots of unity x+y = z+w forces {x,y}={z,w} or
x=-y, z=-w, so E2 = 2n^2 - n + n^2 - n = 3n^2 - 2n.  Excess over it counts p-exceptional
relations (heuristically ~ n^4/p).
Small-field discipline: the sweep runs p well past n^4 where the excess vanishes.
"""
import random
import sys
import numpy as np

random.seed(20261217)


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


def prime_near(target, n):
    k = max(1, target // n)
    while True:
        p = k * n + 1
        if is_prime(p):
            return p
        k += 1


def mu(n, p):
    # element of exact order n
    for g in range(2, 10 ** 6):
        h = pow(g, (p - 1) // n, p)
        if pow(h, n // 2, p) != 1:
            break
    els = [1]
    for _ in range(n - 1):
        els.append(els[-1] * h % p)
    return np.array(els, dtype=np.int64)


def stats(n, p):
    G = mu(n, p)
    S = (G[:, None] + G[None, :]) % p  # p < 2^61 so no overflow
    _, cnt = np.unique(S.ravel(), return_counts=True)
    cnt = cnt.astype(np.int64)
    E2 = int((cnt * cnt).sum())
    E3 = int(sum(int(c) ** 3 for c in cnt[cnt > 2])) + int((cnt[cnt <= 2] ** 3).sum())
    S2 = float((cnt.astype(np.float64) ** 1.5).sum())
    # r(0) = n (antipodes); max over c != 0
    vals, cnt2 = np.unique(S.ravel(), return_counts=True)
    nz = cnt2[vals != 0]
    M = int(nz.max())
    return E2, S2, E3, M


kmax = int(sys.argv[1]) if len(sys.argv) > 1 else 12
print("k  n      log2p   E2/n^2     E2-(3n^2-2n)   S2/n^2   E3/n^3   maxr(c!=0)")
for k in range(6, kmax + 1):
    n = 2 ** k
    exps = [2 * k, 3 * k, 4 * k, 5 * k] + [40, 50, 61]
    targets = sorted(set(min(e, 61) for e in exps))
    for e in targets:
        if 2 ** e < 4 * n:
            continue
        p = prime_near(2 ** e + random.randrange(1, 2 ** max(1, e - 8)), n)
        if p >= 2 ** 62:
            continue
        E2, S2, E3, M = stats(n, p)
        print(f"{k:2d} {n:5d}  {p.bit_length():5d}  {E2 / n**2:9.4f}  {E2 - (3*n*n - 2*n):12d}"
              f"  {S2 / n**2:7.4f}  {E3 / n**3:7.4f}  {M:6d}", flush=True)
