#!/usr/bin/env python3
"""Digit rigidity at generalized Fermat moduli: exact checks.

Ring R = Z[X]/(X^m + 1), m = n/2 a power of two.  For an integer g >= 2 the
element X^u - g (u odd) has norm g^m + 1.

subcommands
  expand m g z trials   random check of |a|_inf >= (g-1)^z |b|_inf for
                        a = prod_{t<=z} (X^{u_t} - g) * b   (Theorem 1)
  short m p c zmax      exact count of nonzero a in {-c..c}^m with
                        a(h^j) = 0 mod p for j = 1, 3, ..., 2z-1 (z = 1..zmax),
                        h a fixed element of order 2m in F_p; meet in the middle.
                        Prints the count next to the first moment (2c+1)^m / p^z.
  primes m lo hi        primes p = 1 mod 2m in [lo, hi], marking those that
                        divide g^m + 1 for some 2 <= g <= 12.

Exact integer arithmetic; standard library only.  Deterministic (seed 1).
"""
import sys, random
from collections import Counter
from itertools import product


def negmul(a, b, m):
    out = [0] * m
    for i, x in enumerate(a):
        if x == 0:
            continue
        for j, y in enumerate(b):
            if y == 0:
                continue
            k = i + j
            if k >= m:
                out[k - m] -= x * y
            else:
                out[k] += x * y
    return out


def is_prime(q):
    if q < 2:
        return False
    i = 2
    while i * i <= q:
        if q % i == 0:
            return False
        i += 1
    return True


def element_of_order(p, n):
    for x in range(2, p):
        h = pow(x, (p - 1) // n, p)
        if pow(h, n // 2, p) == p - 1:
            return h
    raise ValueError


def cmd_expand(m, g, z, trials):
    rng = random.Random(1)
    worst = None
    for _ in range(trials):
        b = [rng.randint(-3, 3) for _ in range(m)]
        if not any(b):
            continue
        a = b
        for _t in range(z):
            u = rng.randrange(1, 2 * m, 2)
            f = [0] * m
            f[0] = -g
            if u < m:
                f[u] += 1
            else:
                f[u - m] -= 1
            a = negmul(a, f, m)
        ratio_num = max(abs(x) for x in a)
        ratio_den = max(abs(x) for x in b)
        assert ratio_num >= (g - 1) ** z * ratio_den, (a, b)
        r = ratio_num / ratio_den
        worst = r if worst is None else min(worst, r)
    print(f"m={m} g={g} z={z} trials={trials}: inequality holds; "
          f"smallest ratio {worst:.3f} against bound {(g - 1) ** z}")


def cmd_short(m, p, c, zmax):
    n = 2 * m
    assert (p - 1) % n == 0 and is_prime(p)
    h = element_of_order(p, n)
    half = m // 2
    digs = range(-c, c + 1)
    pts = [pow(h, 2 * t + 1, p) for t in range(zmax)]
    pw = [[pow(w, i, p) for i in range(m)] for w in pts]
    lo = {}
    for z in range(1, zmax + 1):
        lo[z] = Counter()
    hi = {z: Counter() for z in range(1, zmax + 1)}
    for v in product(digs, repeat=half):
        ev_lo = tuple(sum(v[i] * pw[t][i] for i in range(half)) % p for t in range(zmax))
        ev_hi = tuple((-sum(v[i] * pw[t][half + i] for i in range(half))) % p for t in range(zmax))
        for z in range(1, zmax + 1):
            lo[z][ev_lo[:z]] += 1
            hi[z][ev_hi[:z]] += 1
    out = []
    for z in range(1, zmax + 1):
        cnt = sum(k * hi[z].get(key, 0) for key, k in lo[z].items()) - 1
        out.append((z, cnt, (2 * c + 1) ** m / p ** z))
    tags = [g for g in range(2, 13) if (pow(g, m, p) + 1) % p == 0]
    print(f"m={m} p={p} c={c} small g with p | g^m+1: {tags}")
    for z, cnt, fm in out:
        print(f"  z={z}: short vectors {cnt}   first moment {fm:.4g}")


def cmd_primes(m, lo, hi):
    n = 2 * m
    q = lo - (lo % n) + 1
    while q <= hi:
        if q >= lo and is_prime(q):
            tags = [g for g in range(2, 13) if (pow(g, m, q) + 1) % q == 0]
            print(q, tags if tags else "")
        q += n


def main():
    a = sys.argv[1:]
    if not a or a[0] in ("-h", "--help"):
        print(__doc__)
        return
    if a[0] == "expand":
        cmd_expand(int(a[1]), int(a[2]), int(a[3]), int(a[4]))
    elif a[0] == "short":
        cmd_short(int(a[1]), int(a[2]), int(a[3]), int(a[4]))
    elif a[0] == "primes":
        cmd_primes(int(a[1]), int(a[2]), int(a[3]))
    else:
        print(__doc__)


if __name__ == "__main__":
    main()
