#!/usr/bin/env python3
"""FB / galois-transversality probe (2026-09-06) — the two seam numbers, the Parseval-sharp
ceiling, its tightness, and the coverage census against BOTH ceilings (exact arithmetic).

Companion to ArkLib/Research/ProximityGap/Frontier/_FBGaloisTransversalitySharpCeiling.lean and
docs/kb/deltastar-fable-galois-transversality-2026-09-06.md.

Setting.  n = 2m a power of two, R = Z[zeta_n], phi(n) = m.  A support-6 height-1 relation is
beta = sum_j c_j zeta^j with c in {0,+-1}^m, exactly six nonzero entries ("no-fold": the six
mu_n-elements occupy six distinct reduced positions; a fold zeta^j - zeta^{j+m} = 2 zeta^j
gives entries +-2 and is the "folded" class).  For p = 1 mod n the m odd embeddings
a -> g^a (g a primitive n-th root mod p) are the degree-one primes P_a; the coverage
cov(c) = #{a odd : c(g^a) = 0 mod p} distinct primes dividing beta gives p^cov | N(beta).

Ceilings on cov (log|N| <= ...):
  l1     (OC-PIECEB):  |N| <= 6^m        -> cov <= m log6 / log p      (= (n/2) log6/log p)
  sharp  (this lane):  |N| <= 6^{m/2}    -> cov <= (m/2) log6 / log p  (= (n/4) log6/log p)
                                                                        = G82 crtThreshold
So cov >= 2 is *permitted by the l1 ceiling* for p <= 6^{m/2} but *forbidden by the sharp
ceiling* for p > 6^{m/4}: the window 6^{m/4} < p <= 6^{m/2} discriminates the two.

Part 0: the two doctrine-v2 numbers reconstructed at p = n^4 and at the prize prime.
Part A: envelope tightness — max over no-fold c of log|N(c)| against (m/2) log 6 (sharp) and
        m log 6 (l1); the argmax exact-verified by an integer determinant (Bareiss).  Also
        the folded class against (m/2) log(sum c^2) (expect equality: AvRH b(6)^2 = 12).
Part B: exact coverage census, all no-fold c, all odd embeddings, primes p = 1 mod n:
        max cov, #{c : cov >= 2}, against the sharp/l1 allowances; the discriminating window.

Exact arithmetic in every gate (integer modular evaluation; integer determinant for the
argmax); floats only for the archimedean log|N| ranking.

usage: nice -n 10 python3 scripts/probes/fb_galois_transversality.py [--quick]
"""
from __future__ import annotations

import itertools
import math
import sys
import time

import numpy as np

QUICK = "--quick" in sys.argv


# ----------------------------------------------------------------------------------------
# helpers
# ----------------------------------------------------------------------------------------
def is_prime(q: int) -> bool:
    if q < 2:
        return False
    for r in (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37):
        if q % r == 0:
            return q == r
    d, s = q - 1, 0
    while d % 2 == 0:
        d //= 2
        s += 1
    for a in (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37):
        x = pow(a, d, q)
        if x in (1, q - 1):
            continue
        for _ in range(s - 1):
            x = x * x % q
            if x == q - 1:
                break
        else:
            return False
    return True


def primes_1_mod(n: int, lo: int, hi: int):
    q = lo + ((1 - lo) % n)
    while q <= hi:
        if is_prime(q):
            yield q
        q += n


def primitive_root_of_unity(n: int, p: int) -> int:
    """A primitive n-th root of unity mod p (p = 1 mod n)."""
    assert (p - 1) % n == 0
    e = (p - 1) // n
    for x in range(2, p):
        g = pow(x, e, p)
        if pow(g, n // 2, p) == p - 1:  # order exactly n (n a power of two)
            return g
    raise RuntimeError("no primitive root found")


def bareiss_det(M: list[list[int]]) -> int:
    """Exact integer determinant (fraction-free Gaussian elimination)."""
    A = [row[:] for row in M]
    n = len(A)
    sign = 1
    prev = 1
    for k in range(n - 1):
        if A[k][k] == 0:
            sw = next((i for i in range(k + 1, n) if A[i][k] != 0), None)
            if sw is None:
                return 0
            A[k], A[sw] = A[sw], A[k]
            sign = -sign
        for i in range(k + 1, n):
            for j in range(k + 1, n):
                A[i][j] = (A[i][j] * A[k][k] - A[i][k] * A[k][j]) // prev
        prev = A[k][k]
    return sign * A[n - 1][n - 1]


def negacyclic_norm_exact(c: np.ndarray) -> int:
    """|N(beta)| = |det(mult-by-beta on Z[X]/(X^m+1))| exactly, for integer vector c."""
    m = len(c)
    M = [[0] * m for _ in range(m)]
    for j in range(m):  # column j = coefficients of X^j * beta
        for i in range(m):
            cij = int(c[i])
            if cij == 0:
                continue
            k = i + j
            if k < m:
                M[k][j] += cij
            else:
                M[k - m][j] -= cij
    return abs(bareiss_det(M))


# ----------------------------------------------------------------------------------------
# Part 0: the two numbers
# ----------------------------------------------------------------------------------------
def part0():
    print("=" * 96)
    print("PART 0 - the doctrine-v2 seam numbers reconstructed (units of n/ln n)")
    print("  l1 ceiling  = (n/2) ln6 / ln p   [OC-PIECEB valuation_log_ceiling, H=6, phi=n/2]")
    print("  sharp cap   = (n/4) ln6 / ln p   [this lane: Parseval/AM-GM]  = G82 crtThreshold")
    print("  n/ln p      = the only natural quantity equal to 0.25 n/ln n at p = n^4")
    print(f"  ln6/8 = {math.log(6)/8:.4f}   ln6/16 = {math.log(6)/16:.4f}   1/4 = 0.2500")
    print("  n         p            l1/(n/ln n)  sharp/(n/ln n)  (n/ln p)/(n/ln n)   sharp cap (abs)")
    for k in (5, 6, 10, 20, 30):
        n = 2 ** k
        for label, p in (("n^4", n ** 4), ("n*2^128", n * 2 ** 128)):
            lnp = math.log(p)
            unit = n / math.log(n)
            l1 = (n / 2) * math.log(6) / lnp
            sh = (n / 4) * math.log(6) / lnp
            print(f"  2^{k:<3d} {label:<11s} {l1/unit:10.4f}    {sh/unit:10.4f}      {(n/lnp)/unit:10.4f}     {sh:14.6g}")
    print()


# ----------------------------------------------------------------------------------------
# Part A: envelope tightness (archimedean side)
# ----------------------------------------------------------------------------------------
def part_a(m: int, chunk: int = 4000):
    n = 2 * m
    t0 = time.time()
    zeta = np.exp(1j * np.pi / m)  # primitive 2m-th root
    ts = np.arange(m)
    W = zeta ** np.outer(2 * ts + 1, np.arange(m))  # W[t, j] = zeta^{(2t+1) j}
    subsets = np.array(list(itertools.combinations(range(m), 6)), dtype=np.int64)
    signs = np.array([(1,) + s for s in itertools.product((-1, 1), repeat=5)], dtype=np.float64)
    ns = len(subsets)
    best = -1.0
    best_arg = None
    tot = 0.0
    cnt = 0
    hist_edges = np.linspace(0.0, 1.05, 22)
    hist = np.zeros(len(hist_edges) - 1, dtype=np.int64)
    sharp = (m / 2) * math.log(6)
    for s0 in range(0, ns, chunk):
        sub = subsets[s0:s0 + chunk]  # (B, 6)
        G = W[:, sub]  # (m, B, 6)
        G = np.transpose(G, (1, 0, 2))  # (B, m, 6)
        E = np.einsum("bti,si->bst", G, signs)  # (B, 32, m)
        logN = np.log(np.abs(E)).sum(axis=2)  # (B, 32)
        ratio = logN / sharp
        tot += ratio.sum()
        cnt += ratio.size
        hist += np.histogram(np.clip(ratio, 0, 1.049), bins=hist_edges)[0]
        i = np.argmax(logN)
        bi, si = np.unravel_index(i, logN.shape)
        if logN[bi, si] > best:
            best = float(logN[bi, si])
            best_arg = (sub[bi].copy(), signs[si].copy())
    # exact verification of the argmax
    c = np.zeros(m, dtype=np.int64)
    c[best_arg[0]] = best_arg[1].astype(np.int64)
    Nexact = negacyclic_norm_exact(c)
    logNexact = math.log(Nexact)
    print(f"  n={n:3d} m={m:2d}: no-fold support-6 vectors={ns*32} "
          f"max log|N|/((m/2)ln6)={best/sharp:.4f}  max log|N|/(m ln6)={best/(2*sharp):.4f}  "
          f"mean ratio(sharp)={tot/cnt:.4f}  [{time.time()-t0:.1f}s]")
    print(f"     argmax positions={best_arg[0].tolist()} signs={best_arg[1].astype(int).tolist()} "
          f"|N|_exact={Nexact}  ln|N|_exact={logNexact:.6f}  float={best:.6f}  "
          f"|diff|={abs(logNexact-best):.2e}  6^(m/2)={6**(m/2):.6g}  ratio |N|/6^(m/2)={Nexact/6**(m/2):.4g}")
    print("     histogram of log|N|/((m/2)ln6) over all no-fold vectors:")
    print("       " + " ".join(f"{hist_edges[i]:.2f}:{hist[i]}" for i in range(len(hist)) if hist[i]))
    # folded class: entries in {0,+-1,+-2} with sum|c| = 6 (six mu_n terms after folding)
    best_f = -1.0
    best_f_arg = None
    for k2 in (1, 2, 3):  # number of +-2 entries
        k1 = 6 - 2 * k2
        for pos2 in itertools.combinations(range(m), k2):
            rest = [j for j in range(m) if j not in pos2]
            for pos1 in itertools.combinations(rest, k1):
                for sg2 in itertools.product((-2, 2), repeat=k2):
                    if sg2[0] < 0:
                        continue
                    for sg1 in itertools.product((-1, 1), repeat=k1):
                        c = np.zeros(m)
                        c[list(pos2)] = sg2
                        if k1:
                            c[list(pos1)] = sg1
                        E = W @ c
                        logN = float(np.log(np.abs(E)).sum())
                        S = float((c * c).sum())
                        r = logN / ((m / 2) * math.log(S))
                        if r > best_f:
                            best_f = r
                            best_f_arg = (c.astype(int).tolist(), S, logN)
                if m >= 16 and k2 == 1:
                    break  # k2=1 class is huge at m>=16; a sample of pos2 suffices
    c, S, logN = best_f_arg
    Nex = negacyclic_norm_exact(np.array(c))
    print(f"     folded class (entries in {{0,+-1,+-2}}, sum|c|=6): max log|N|/((m/2) ln sum c^2)={best_f:.6f} "
          f"at c={c} (sum c^2={S:.0f}); exact |N|={Nex} vs (sum c^2)^(m/2)={S**(m/2):.6g}")
    print()


# ----------------------------------------------------------------------------------------
# Part B: exact coverage census
# ----------------------------------------------------------------------------------------
def coverage_census(m: int, p: int, subsets: np.ndarray, signs: np.ndarray):
    """Return (census_size, max_cov, n_cov_ge2, cov_hist) over all no-fold support-6 vectors
    (up to global sign), exact mod-p arithmetic.  Uses Galois equidistribution: every vector
    with cov>=1 is conjugate to one vanishing at the embedding a=1, and cov is Galois
    invariant, so max cov and the cov-profile of the a=1 census are those of the whole pool
    (counts scale by m/cov per orbit)."""
    n = 2 * m
    g = primitive_root_of_unity(n, p)
    gp = np.array([pow(g, j, p) for j in range(m)], dtype=np.int64)  # embedding a=1
    hits = []
    B = 200000
    for s0 in range(0, len(subsets), B):
        vals = gp[subsets[s0:s0 + B]]  # (B, 6)
        E1 = (vals @ signs.T) % p  # (B, 32)  (|entries| < 6p < 2^63)
        h = np.argwhere(E1 == 0)
        h[:, 0] += s0
        hits.append(h)
    hit = np.concatenate(hits) if hits else np.zeros((0, 2), dtype=np.int64)
    census = len(hit)
    if census == 0:
        return 0, 0, 0, {}
    odd_as = [a for a in range(1, n, 2)]
    # all odd embeddings: powers g^{a j}
    P = np.array([[pow(g, (a * j) % n, p) for j in range(m)] for a in odd_as], dtype=np.int64)  # (m, m)
    cov_hist: dict[int, int] = {}
    maxcov = 0
    nge2 = 0
    for bi, si in hit:
        idx = subsets[bi]
        sg = signs[si]
        ev = (P[:, idx] @ sg) % p  # (m,)
        cov = int((ev == 0).sum())
        cov_hist[cov] = cov_hist.get(cov, 0) + 1
        if cov > maxcov:
            maxcov = cov
        if cov >= 2:
            nge2 += 1
    return census, maxcov, nge2, cov_hist


def part_b(m: int, prime_list: list[int]):
    n = 2 * m
    subsets = np.array(list(itertools.combinations(range(m), 6)), dtype=np.int64)
    signs = np.array([(1,) + s for s in itertools.product((-1, 1), repeat=5)], dtype=np.int64)
    npool = len(subsets) * 32
    sharp_gate = 6 ** (m / 4)  # cov>=2 impossible for p > this (sharp)
    l1_gate = 6 ** (m / 2)  # cov>=2 impossible for p > this (l1)
    print(f"  n={n} m={m}: pool={npool} no-fold vectors (up to sign); "
          f"sharp gate 6^(m/4)={sharp_gate:.6g}, l1 gate 6^(m/2)={l1_gate:.6g}")
    print("    p          census   pool/p   maxcov  #cov>=2   sharp_allow   l1_allow   window")
    for p in prime_list:
        t0 = time.time()
        census, maxcov, nge2, hist = coverage_census(m, p, subsets, signs)
        sa = (m / 2) * math.log(6) / math.log(p)
        la = m * math.log(6) / math.log(p)
        win = ("BOTH-permit" if p <= sharp_gate else ("L1-ONLY" if p <= l1_gate else "neither"))
        flag = ""
        if maxcov > math.floor(sa + 1e-12):
            flag = "  <-- VIOLATES SHARP CEILING (impossible if certificate identity holds)"
        print(f"    {p:<9d} {census:8d} {npool/p:8.1f}   {maxcov:3d}   {nge2:7d}   {sa:9.3f}   {la:9.3f}   {win}"
              f"  hist={dict(sorted(hist.items()))}  [{time.time()-t0:.1f}s]{flag}")
    print()


def main():
    t0 = time.time()
    print("fb_galois_transversality.py — 2026-09-06 (QUICK=%s)" % QUICK)
    part0()
    print("=" * 96)
    print("PART A - archimedean envelope tightness (no-fold support-6 +-1 relations in Z[zeta_n])")
    for m in ((8, 16) if QUICK else (8, 16, 32)):
        part_a(m)
    print("=" * 96)
    print("PART B - exact coverage census vs the two ceilings (all no-fold support-6 vectors, all odd embeddings)")
    # n=16 (m=8): sharp gate 6^2=36 -> only p=17 permits cov>=2; l1 gate 6^4=1296.
    part_b(8, list(primes_1_mod(16, 17, 1400)))
    # n=32 (m=16): sharp gate 6^4=1296; l1 gate 6^8=1679616.  Bracket both gates.
    ps32 = list(primes_1_mod(32, 97, 1296))
    ps32 += list(primes_1_mod(32, 1297, 6000))
    ps32 += [q for q in primes_1_mod(32, 20000, 21000)][:2]
    ps32 += [q for q in primes_1_mod(32, 100000, 100500)][:2]
    ps32 += [q for q in primes_1_mod(32, 1000000, 1000400)][:2]
    ps32 += [q for q in primes_1_mod(32, 1600000, 1600400)][:1]
    ps32 += [q for q in primes_1_mod(32, 1700000, 1700400)][:1]
    ps32 += [q for q in primes_1_mod(32, 32 ** 4, 32 ** 4 + 400)][:1]  # p ~ n^4
    part_b(16, ps32)
    if not QUICK:
        # n=64 (m=32): sharp gate 6^8=1679616; l1 gate 6^16 ~ 2.8e12.  Sample below and above.
        ps64 = [q for q in primes_1_mod(64, 193, 3000)][:6]
        ps64 += [q for q in primes_1_mod(64, 20000, 20400)][:1]
        ps64 += [q for q in primes_1_mod(64, 264961, 265000)][:1]  # the r369 canonical cell
        ps64 += [q for q in primes_1_mod(64, 1000000, 1000400)][:1]
        ps64 += [q for q in primes_1_mod(64, 1700000, 1700400)][:1]
        ps64 += [q for q in primes_1_mod(64, 64 ** 4, 64 ** 4 + 400)][:1]  # p ~ n^4
        part_b(32, ps64)
    print(f"total {time.time()-t0:.1f}s")


if __name__ == "__main__":
    main()
