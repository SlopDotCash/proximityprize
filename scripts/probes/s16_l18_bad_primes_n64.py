#!/usr/bin/env python3
"""Lane 18: exact bad-prime set of the chord-triple classification at n = 64.

Same computation as s16_l18_bad_primes.py, organised for n = 64: marked triples {0,b1},{..},{..}
are enumerated only for b1 in {1,2,4,8,16,32} (every marked triple is a Galois conjugate of one of
these, and norms are Galois invariant); the tower is run in int64 down to Q(i) (all intermediate
coefficients are bounded by 12^16 < 2^63) and the last step a^2 + b^2 is done in Python integers.
Distinct norms are factored with PARI/GP (`gp -q`).  IL_p is then computed at every bad prime
p = 1 mod 64 (vectorised for p < 2^31, plain Python above).

usage: s16_l18_bad_primes_n64.py norms | il [budget_seconds [lo hi]] | hist
"""
import sys, itertools, subprocess, time, json, os
import numpy as np
from s16_l18_bad_primes import det_vectors, il_constant, il_constant_np

N = 64
NORMS = os.path.expanduser('~/l18-run/norms64.json')

def triples_for_b1(n, b1):
    rest = [x for x in range(1, n) if x != b1]
    Q = np.array(list(itertools.combinations(rest, 4)), dtype=np.int64)
    w, x, y, z = Q[:, 0], Q[:, 1], Q[:, 2], Q[:, 3]
    o = np.zeros_like(w); b = np.full_like(w, b1)
    return np.concatenate([np.stack([o, b, w, x, y, z], 1), np.stack([o, b, w, y, x, z], 1),
                           np.stack([o, b, w, z, x, y], 1)])

def tower_to_gauss(V):
    h = V.shape[1]
    while h > 2:
        W = V.copy(); W[:, 1::2] *= -1
        P = np.zeros((V.shape[0], h // 2), dtype=np.int64)
        for i in range(h):
            for j in range(h):
                k = i + j
                if k % 2: continue
                sign = 1
                if k >= h:
                    k -= h; sign = -1
                P[:, k // 2] += sign * V[:, i] * W[:, j]
        V = P; h //= 2
    return V

def norms():
    t0 = time.time()
    allnorms = set(); maxl2 = 0; nzero = 0; total = 0
    for b1 in (1, 2, 4, 8, 16, 32):
        T = triples_for_b1(N, b1)
        V = det_vectors(N, T)
        l2 = (V * V).sum(axis=1)
        G = np.abs(tower_to_gauss(V))
        G.sort(axis=1)
        U = np.unique(G, axis=0)
        z = int(((G[:, 0] == 0) & (G[:, 1] == 0)).sum())
        nzero += z; total += T.shape[0]
        maxl2 = max(maxl2, int(l2.max()))
        for a, b in U.tolist():
            if a or b:
                allnorms.add(a * a + b * b)
        print(f"b1 = {b1}: {T.shape[0]} triples, {z} char-0 concurrent, distinct norms so far "
              f"{len(allnorms)}  [{time.time() - t0:.0f}s]", flush=True)
    print(f"n = {N}: triples examined {total} (Galois representatives), char-0 concurrent among "
          f"them {nzero}; max sum c_j^2 = {maxl2}; max |N(D)| = {max(allnorms)} "
          f"(46^(n/4) = {46 ** (N // 4)}, 12^(n/2) = {12 ** (N // 2)})")
    json.dump(sorted(allnorms), open(NORMS, 'w'))

def factor_all():
    vals = json.load(open(NORMS))
    prog = "".join(f"print(factor({v})[,1]~);\n" for v in vals)
    out = subprocess.run(['gp', '-q', '-s', '512M'], input=prog, capture_output=True, text=True).stdout
    primes = set()
    for line in out.splitlines():
        for tok in line.strip().strip('[]').split(','):
            tok = tok.strip()
            if tok:
                primes.add(int(tok))
    return vals, primes

def il():
    t0 = time.time()
    vals, primes = factor_all()
    bad = sorted(q for q in primes if q % N == 1)
    other = sorted(q for q in primes if q % N != 1 and q != 2)
    print(f"n = {N}: distinct nonzero norms {len(vals)}; primes p = 1 mod {N} dividing some norm "
          f"(accidental triples exist): {len(bad)}; other odd primes: {len(other)}")
    print("  smallest:", bad[:30])
    print("  largest:", bad[-12:])
    print("  count by size: <2^16:", sum(q < 2 ** 16 for q in bad), " <2^31:",
          sum(q < 2 ** 31 for q in bad), " >=2^31:", sum(q >= 2 ** 31 for q in bad), flush=True)
    fails = []; checked = 0
    budget = float(sys.argv[2]) if len(sys.argv) > 2 else 3600.0
    lo = int(sys.argv[3]) if len(sys.argv) > 3 else 0
    hi = int(sys.argv[4]) if len(sys.argv) > 4 else 10 ** 40
    bad = [q for q in bad if lo <= q < hi]
    print(f"  checking the {len(bad)} bad primes in [{lo}, {hi})", flush=True)
    for q in bad:
        if time.time() - t0 > budget:
            break
        c, hist = il_constant_np(N, q) if q < 2 ** 31 else il_constant(N, q)
        checked += 1
        if c > 3:
            fails.append((q, c))
            print(f"  IL fails at p = {q}: constant {c}, histogram {hist}", flush=True)
    print(f"IL_p computed at the {checked} smallest of the {len(bad)} bad primes "
          f"(up to {bad[checked - 1] if checked else None}); IL_3 fails at {len(fails)}; "
          f"largest failing prime {max(f[0] for f in fails) if fails else None}  "
          f"[{time.time() - t0:.0f}s]")
    print("all failing primes:", fails)

def hist():
    """bad primes by dyadic range, against all primes p = 1 mod 64 in the range."""
    from sympy import primerange
    vals, primes = factor_all()
    bad = sorted(q for q in primes if q % N == 1)
    print("range        primes=1mod64   bad   fraction   heuristic min(1, n^5/(96 p))")
    for k in range(7, 37):
        lo, hi = 2 ** k, 2 ** (k + 1)
        nb = sum(lo <= q < hi for q in bad)
        if k <= 31:
            tot = sum(1 for q in primerange(lo, hi) if q % N == 1) if k <= 27 else None
        else:
            tot = None
        est = (hi - lo) / (32 * (k + 0.5) * 0.6931) if tot is None else tot
        frac = nb / est if est else 0
        print(f"[2^{k},2^{k+1})  {('%d' % tot) if tot is not None else ('~%.3g' % est):>12}  {nb:5d}  "
              f"{frac:9.2e}   {min(1.0, N ** 5 / (96 * 1.5 * lo)):.2e}")

if __name__ == '__main__':
    {'norms': norms, 'il': il, 'hist': hist}[sys.argv[1]]()
