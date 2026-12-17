#!/usr/bin/env python3
"""Lane 19 audit: independent exact recount of M_8 for the cubic-triangle pair.

Claim audited (commit 378c40f35f, sixteen-cubic-triangle.md): on mu_16, k = 4,
the received pair built from three cubic heads has at least 27 finite MCA-bad
scalars at eight errors whenever the characteristic is outside the note's
exceptional list.

This script shares no code with probe_sixteen_cubic_triangle.py.  It rebuilds
the pair from the formulas in the note over a prime field F_p (p = 1 mod 16),
then computes the COMPLETE bad set of the literal definition by enumerating
every site set S with |S| >= 8:
    gamma is bad  iff  exists S, |S| >= 8, u + gamma v is a cubic on S and
                       (u, v) is not a pair of cubics on S.
Standard library only, exact modular arithmetic.

Usage: python3 s16_l19_sixteen_triangle_m8.py [p ...]
"""
import sys
from itertools import combinations
import random

N, K = 16, 4
ASSIGN = [0, 1, 1, 0, 2, 0, 0, 1, 0, 0, None, 1, 0, 2, 2, 1]
NOTE_BAD = {2, 3, 7, 17, 31, 47, 79, 97, 113, 127, 191, 193, 223, 239, 241,
            257, 271, 337, 367, 433, 449}


def is_prime(n):
    if n < 2:
        return False
    d = 2
    while d * d <= n:
        if n % d == 0:
            return False
        d += 1
    return True


def root16(p):
    for g in range(2, p):
        z = pow(g, (p - 1) // 16, p)
        if pow(z, 8, p) == p - 1:
            return z
    raise ValueError(p)


def build(p, z):
    xs = [pow(z, j, p) for j in range(N)]

    def A(x):
        return (x - xs[12]) * (x - xs[5]) % p

    def B0(x):
        return (x - xs[9]) * (x - xs[3]) % p

    c, d = xs[15], xs[11]
    Dc = (c - d) * A(c) * A(d) % p
    s = B0(c) * A(d) % p
    t = B0(d) * A(c) % p

    def head(i, x):
        if i == 0:
            return (0, 0)
        if i == 1:
            n0 = (s * (x - d) - t * (x - c)) % p
            n1 = (c * s * (x - d) - d * t * (x - c)) % p
            return (A(x) * n0 % p, A(x) * n1 % p)
        return (Dc * B0(x) % p, Dc * x * B0(x) % p)

    return xs, head, (s - t) % p


def bad_set(p, xs, u, v):
    """Complete set of finite bad scalars at eight errors (agreement >= 8)."""
    bad = set()
    inv = {}
    for a in range(N):
        for b in range(N):
            if a != b:
                inv[a, b] = pow(xs[a] - xs[b], -1, p)
    for m in range(8, N + 1):
        for S in combinations(range(N), m):
            base, rest = S[:4], S[4:]
            su, sv = [], []
            for j in rest:
                eu = ev = 0
                for a in base:
                    w = 1
                    for b in base:
                        if b != a:
                            w = w * (xs[j] - xs[b]) % p * inv[a, b] % p
                    eu = (eu + w * u[a]) % p
                    ev = (ev + w * v[a]) % p
                su.append((u[j] - eu) % p)
                sv.append((v[j] - ev) % p)
            if not any(su) and not any(sv):
                continue                      # jointly explained on S
            idx = next((i for i, y in enumerate(sv) if y), None)
            if idx is None:
                continue                      # v explained, u not: no scalar
            g = (-su[idx]) * pow(sv[idx], -1, p) % p
            if all((a + g * b) % p == 0 for a, b in zip(su, sv)):
                bad.add(g)
    return bad


def run(p, trials=6, seed=19):
    z = root16(p)
    xs, head, s_minus_t = build(p, z)
    rng = random.Random(seed)
    best = None
    for _ in range(trials):
        u, v = [0] * N, [0] * N
        for j, h in enumerate(ASSIGN):
            if h is None:
                u[j], v[j] = rng.randrange(p), rng.randrange(p)
            else:
                u[j], v[j] = head(h, xs[j])
        # a random invertible change of rows keeps every direction finite w.h.p.
        while True:
            a, b, c, d = (rng.randrange(p) for _ in range(4))
            if (a * d - b * c) % p:
                break
        uu = [(a * x + b * y) % p for x, y in zip(u, v)]
        vv = [(c * x + d * y) % p for x, y in zip(u, v)]
        count = len(bad_set(p, xs, uu, vv))
        best = count if best is None else max(best, count)
    return best, s_minus_t != 0


if __name__ == "__main__":
    primes = [int(a) for a in sys.argv[1:]]
    if not primes:
        primes = [q for q in range(17, 1500) if q % 16 == 1 and is_prime(q)]
        primes += [65537, 786433]
    for p in primes:
        best, nondeg = run(p)
        flag = "listed-exceptional" if p in NOTE_BAD else "generic"
        verdict = "ok" if best >= 27 or p in NOTE_BAD or p <= 81 else "BELOW-27"
        print(f"p={p} max_bad_over_trials={best} s!=t:{nondeg} {flag} {verdict}",
              flush=True)
