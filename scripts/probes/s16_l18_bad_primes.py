#!/usr/bin/env python3
"""Lane 18: exact set of primes at which the characteristic-0 classification of concurrent
chord triples of mu_n (n = 16, 32) fails to transfer, and the exact set at which IL_3 fails.

For every triple of pairwise disjoint chords of Z/n with 0 on the first chord ("marked"), the
involution determinant D is an element of Z[zeta_n]; a prime p = 1 mod n has an accidental
concurrent triple iff p divides the norm N(D) of some D != 0.  Norms are computed exactly in
int64 through the tower Q(zeta_n) > Q(zeta_{n/2}) > ... > Q (N(D) = N(D(x) D(-x))), factored,
and each bad prime is then checked directly for the involution-lemma constant IL_p.

usage: s16_l18_bad_primes.py N
"""
import sys, itertools, time
import numpy as np
from sympy import factorint

def marked_triples(n):
    rows = []
    pts = list(range(1, n))
    for b1 in pts:
        rest = [x for x in pts if x != b1]
        for quad in itertools.combinations(rest, 4):
            w, x, y, z = quad
            rows.append((0, b1, w, x, y, z))
            rows.append((0, b1, w, y, x, z))
            rows.append((0, b1, w, z, x, y))
    return np.array(rows, dtype=np.int64)

def det_vectors(n, T):
    h = n // 2
    a1, b1, a2, b2, a3, b3 = [T[:, i] for i in range(6)]
    A1, A2, A3 = a1 + b1, a2 + b2, a3 + b3
    plus = [A1 + a3, A1 + b3, A2 + a1, A2 + b1, A3 + a2, A3 + b2]
    minus = [A1 + a2, A1 + b2, A2 + a3, A2 + b3, A3 + a1, A3 + b1]
    V = np.zeros((T.shape[0], h), dtype=np.int64)
    idx = np.arange(T.shape[0])
    for sgn, lst in ((1, plus), (-1, minus)):
        for ex in lst:
            ex = ex % n
            s = np.where(ex >= h, -sgn, sgn)
            np.add.at(V, (idx, ex % h), s)
    return V

def norm_tower(V):
    """V: (rows, h) coefficients mod x^h + 1.  Returns exact norms (int64)."""
    h = V.shape[1]
    while h > 1:
        W = V.copy()
        W[:, 1::2] *= -1                    # D(-x)
        P = np.zeros((V.shape[0], h // 2), dtype=np.int64)
        for i in range(h):
            for j in range(h):
                k = i + j
                if k % 2:
                    continue                # D(x) D(-x) is even
                sign = 1
                if k >= h:
                    k -= h; sign = -1
                P[:, k // 2] += sign * V[:, i] * W[:, j]
        V = P; h //= 2
    return V[:, 0]

def root_of_order(n, p):
    g = 2
    while True:
        z = pow(g, (p - 1) // n, p)
        if pow(z, n // 2, p) == p - 1:
            return z
        g += 1

def il_constant_np(n, p):
    """same as il_constant, vectorised; requires p < 2^31."""
    z = root_of_order(n, p)
    mu = np.array([pow(z, i, p) for i in range(n)], dtype=np.int64)
    B, C, Dd = [], [], []
    for b in range(1, n):
        for c in range(1, n):
            if c == b: continue
            for d in range(c + 1, n):
                if d == b: continue
                B.append(b); C.append(c); Dd.append(d)
    B = np.array(B); C = np.array(C); Dd = np.array(Dd)
    s1 = (mu[0] + mu[B]) % p; A1 = mu[B]
    s2 = (mu[C] + mu[Dd]) % p; A2 = mu[(C + Dd) % n]
    dA = (A1 - A2) % p
    ok = dA != 0
    inv = np.array([pow(int(x), -1, p) if x else 0 for x in dA.tolist()], dtype=np.int64)
    Q = (s1 - s2) % p * inv % p
    P = (s1 - Q * A1) % p
    ok &= ~((P == 0) & (Q == 0))
    ok &= (P * Q % p != 1)
    cnt = np.zeros(len(B), dtype=np.int64)
    def powmod(x, e):
        r = np.ones_like(x); x = x % p
        while e:
            if e & 1: r = r * x % p
            x = x * x % p; e >>= 1
        return r
    for i in range(n):
        x = int(mu[i])
        den = (1 - Q * x) % p
        num = (P - x) % p
        good = (den != 0) & (num != x * den % p) & (powmod(num, n) == powmod(den, n))
        cnt += good
    k = (cnt // 2)[ok]
    return int(k.max()), dict(zip(*[v.tolist() for v in np.unique(k, return_counts=True)]))

def il_constant(n, p):
    """max number of 2-cycles in mu_n of an involution x+y = P+Q xy of type 'other' (mod p)
    determined by two disjoint chords, the first containing zeta^0."""
    z = root_of_order(n, p)
    mu = [pow(z, i, p) for i in range(n)]
    best = 0; hist = {}
    for b in range(1, n):
        s1 = (mu[0] + mu[b]) % p; A1 = mu[b]
        for c in range(1, n):
            if c == b: continue
            for d in range(c + 1, n):
                if d == b: continue
                s2 = (mu[c] + mu[d]) % p; A2 = mu[(c + d) % n]
                if A1 == A2: continue                      # c/x type
                Q = (s1 - s2) * pow(A1 - A2, -1, p) % p
                P = (s1 - Q * A1) % p
                if P == 0 and Q == 0: continue             # -x type
                if P * Q % p == 1: continue                # degenerate
                cnt = 0
                for x in mu:
                    den = (1 - Q * x) % p
                    if den == 0: continue
                    num = (P - x) % p
                    if num == x * den % p: continue        # fixed point
                    if pow(num, n, p) == pow(den, n, p):
                        cnt += 1
                k = cnt // 2
                hist[k] = hist.get(k, 0) + 1
                best = max(best, k)
    return best, hist

def main():
    n = int(sys.argv[1])
    t0 = time.time()
    T = marked_triples(n)
    V = det_vectors(n, T)
    l2 = (V * V).sum(axis=1)
    N = np.abs(norm_tower(V))
    zero = (N == 0)
    print(f"n = {n}: marked triples {T.shape[0]}, char-0 concurrent {int(zero.sum())}")
    print(f"max sum c_j^2 over nonzero D: {int(l2[~zero].max())}; histogram of sum c_j^2:",
          dict(zip(*[x.tolist() for x in np.unique(l2[~zero], return_counts=True)])))
    print(f"max |N(D)| = {int(N.max())}  (12^(n/2) = {12 ** (n // 2)}, "
          f"(max l2)^(n/4) = {int(l2[~zero].max()) ** (n // 4)})")
    uniq = np.unique(N[~zero])
    print(f"distinct nonzero norms: {len(uniq)}  [{time.time() - t0:.0f}s]")
    bad = {}; other = set()
    for v in uniq.tolist():
        for q in factorint(v):
            if q % n == 1:
                bad[q] = bad.get(q, 0) + 1
            elif q != 2:
                other.add(q)
    bl = sorted(bad)
    ol = sorted(other)
    print(f"odd primes p != 1 mod {n} dividing some nonzero norm (accidents over F_(p^f)): "
          f"{len(ol)}; largest {ol[-8:]}")
    print(f"primes p = 1 mod {n} dividing some nonzero norm (accidental triples exist): {len(bl)}"
          f"  [{time.time() - t0:.0f}s]")
    print("  smallest:", bl[:40])
    print("  largest:", bl[-12:])
    return n, bl, t0

if __name__ == '__main__':
    n, bl, t0 = main()
    fails = []
    for q in bl:
        c, hist = il_constant_np(n, q) if q < 2 ** 31 else il_constant(n, q)
        if c > 3:
            fails.append((q, c))
            print(f"  IL fails at p = {q}: constant {c}, histogram {hist}", flush=True)
    print(f"IL_3 fails at {len(fails)} of the {len(bl)} bad primes; largest failing prime: "
          f"{max(f[0] for f in fails) if fails else None}  [{time.time() - t0:.0f}s]")
    print("all failing primes:", fails)
