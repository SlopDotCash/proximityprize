#!/usr/bin/env python3
"""Lane 18: order-3 higher-MDS failures of the dimension-4 Reed-Solomon code on mu_n (n = 2^nu).

Pattern (3,3,2): two planes through three points of the twisted cubic and a secant through two
points have a common point iff, with f_i(X) = prod_{x in J_i} (X - x) and J_3 = {a, b},

    f_1(a) f_2(b) = f_1(b) f_2(a),      i.e.   prod_{x in J_1} g(x) = prod_{y in J_2} g(y),
    g(x) = (a - x)/(b - x).

(The cases J_3 meeting J_1 u J_2 never give solutions; |J_1 n J_2| = 1 is the dimension-3
involution condition for {J_1 - x, J_2 - x, J_3}; |J_1 n J_2| = 2 never gives solutions.  So only
eight distinct points are searched.)

Search: a = zeta^0, every b, collisions of prod g over 3-subsets modulo two 31-bit primes, then
exact verification in Z[zeta] (coefficients in the basis 1, ..., zeta^(n/2 - 1)).
Classification of each solution:
  * termwise: the six differences on the left equal the six on the right up to sign and order
    (|1 - zeta^d| equal factor by factor); otherwise the relation needs the duplication identity
    1 - zeta^(2m) = (1 - zeta^m)(1 - zeta^(m + n/2)) (the mechanism of family T in dimension 3);
  * symmetric: some non-identity dihedral map x -> +-x + c preserves {a,b} and {J_1, J_2}.

usage: s16_l18_dim4_332.py N [N ...]
"""
import sys, itertools, time
import numpy as np

P1, P2 = 2147483137, 2147482369   # both = 1 mod 256

def is_prime(m):
    if m < 2: return False
    i = 2
    while i * i <= m:
        if m % i == 0: return False
        i += 1
    return True

def find_prime(n, start):
    p = start - (start % n) + 1
    while not is_prime(p):
        p -= n
    return p

def root(n, p):
    g = 2
    while True:
        z = pow(g, (p - 1) // n, p)
        if pow(z, n // 2, p) == p - 1:
            return z
        g += 1

def exact_zero(n, a, b, X, Y):
    """exact test of prod (a-x) prod (b-y) = prod (b-x) prod (a-y) in Z[zeta]; X, Y arrays (m,3)."""
    h = n // 2
    m = X.shape[0]
    def mulbin(Pm, A, B):
        # multiply rows of Pm by (zeta^A - zeta^B); A, B arrays of exponents
        out = np.zeros_like(Pm)
        idx = np.arange(h)[None, :]
        for E, sg in ((A, 1), (B, -1)):
            E = (E % n)[:, None]
            src = (idx - E) % n          # coefficient of zeta^idx comes from zeta^(idx - E)
            sign = np.where(src >= h, -1, 1)
            out += sg * sign * np.take_along_axis(Pm, src % h, axis=1)
        return out
    L = np.zeros((m, h), dtype=np.int64); L[:, 0] = 1
    R = L.copy()
    av = np.full(m, a); bv = np.full(m, b)
    for i in range(3):
        L = mulbin(L, av, X[:, i]); L = mulbin(L, bv, Y[:, i])
        R = mulbin(R, bv, X[:, i]); R = mulbin(R, av, Y[:, i])
    return (L == R).all(axis=1)

def run(n):
    t0 = time.time()
    p1 = find_prime(n, 2 ** 31 - 1); p2 = find_prime(n, p1 - n)
    mus = []
    for p in (p1, p2):
        z = root(n, p)
        mus.append([pow(z, i, p) for i in range(n)])
    tot = term = sym = 0
    asym_term = asym_dup = dup = 0
    false_pos = 0
    examples = []
    byb = {}
    for b in range(1, n):
        pts = np.array([x for x in range(1, n) if x != b], dtype=np.int64)
        C = np.array(list(itertools.combinations(range(len(pts)), 3)), dtype=np.int64)
        T = pts[C]                                    # (m,3) exponents
        keys = []
        for p, mu in zip((p1, p2), mus):
            g = np.zeros(n, dtype=np.int64)
            for x in pts.tolist():
                g[x] = (mu[0] - mu[x]) * pow(mu[b] - mu[x], -1, p) % p
            k = g[T[:, 0]] * g[T[:, 1]] % p * g[T[:, 2]] % p
            keys.append(k)
        key = keys[0] * (1 << 31) + keys[1]
        order = np.argsort(key, kind='stable')
        ks = key[order]
        # group boundaries
        brk = np.flatnonzero(np.diff(ks)) + 1
        starts = np.concatenate([[0], brk]); ends = np.concatenate([brk, [len(ks)]])
        big = np.flatnonzero(ends - starts >= 2)
        XI = []; YI = []
        for gi in big.tolist():
            idx = order[starts[gi]:ends[gi]]
            if len(idx) == 2:
                XI.append(idx[0]); YI.append(idx[1])
            else:
                ii, jj = np.triu_indices(len(idx), 1)
                XI.extend(idx[ii].tolist()); YI.extend(idx[jj].tolist())
        if not XI:
            byb[b] = 0
            continue
        X = T[np.array(XI)]; Y = T[np.array(YI)]
        # disjointness
        dis = np.ones(len(X), dtype=bool)
        for i in range(3):
            for j in range(3):
                dis &= X[:, i] != Y[:, j]
        X = X[dis]; Y = Y[dis]
        if len(X) == 0:
            byb[b] = 0
            continue
        ok = exact_zero(n, 0, b, X, Y)
        false_pos += int((~ok).sum())
        X = X[ok]; Y = Y[ok]
        byb[b] = len(X)
        tot += len(X)
        if len(X) == 0:
            continue
        # termwise test
        def absd(D):
            D = D % n
            return np.sort(np.minimum(D, n - D), axis=1)
        Ld = absd(np.concatenate([0 - X, b - Y], axis=1))
        Rd = absd(np.concatenate([b - X, 0 - Y], axis=1))
        tw = (Ld == Rd).all(axis=1)
        # symmetry test
        def canon(Xm, Ym):
            Xs = np.sort(Xm % n, axis=1); Ys = np.sort(Ym % n, axis=1)
            A = Xs[:, 0] * n * n + Xs[:, 1] * n + Xs[:, 2]
            B = Ys[:, 0] * n * n + Ys[:, 1] * n + Ys[:, 2]
            return np.minimum(A, B), np.maximum(A, B)
        c0 = canon(X, Y)
        maps = [(-1, b)]
        if 2 * b % n == 0:
            maps += [(-1, 0), (1, n // 2)]
        sy = np.zeros(len(X), dtype=bool)
        for eps, c in maps:
            c1 = canon(eps * X + c, eps * Y + c)
            sy |= (c0[0] == c1[0]) & (c0[1] == c1[1])
        term += int(tw.sum()); dup += int((~tw).sum()); sym += int(sy.sum())
        asym_term += int((tw & ~sy).sum()); asym_dup += int((~tw & ~sy).sum())
        sel = np.flatnonzero(~tw & ~sy)
        for i in sel[:2].tolist():
            if len(examples) < 6:
                examples.append((b, X[i].tolist(), Y[i].tolist()))
    print(f"n = {n}: solutions with a = 0 (all b): {tot}   [false positives of the modular "
          f"filter removed by the exact test: {false_pos}]")
    print(f"   termwise {term}, duplication type {dup}; symmetric {sym}, asymmetric {tot - sym} "
          f"(asymmetric termwise {asym_term}, asymmetric duplication {asym_dup})")
    nz = {b: c for b, c in byb.items() if c}
    print(f"   solutions by b (nonzero only, b <= n/2): "
          f"{ {b: c for b, c in nz.items() if b <= n // 2} }")
    print(f"   examples of asymmetric duplication-type solutions (b, J1, J2): {examples}")
    print(f"   [{time.time() - t0:.0f}s]", flush=True)
    return tot, term, dup, sym, asym_term, asym_dup

if __name__ == '__main__':
    import math
    prev = None
    for n in map(int, sys.argv[1:]):
        r = run(n)
        if prev:
            print("   growth exponents (log2 ratio to previous n): " +
                  ", ".join(f"{nm} {math.log2(x / y):.2f}" if x and y else f"{nm} -"
                            for nm, x, y in zip(("total", "termwise", "duplication", "symmetric",
                                                 "asym-termwise", "asym-duplication"), r, prev)))
        prev = r
