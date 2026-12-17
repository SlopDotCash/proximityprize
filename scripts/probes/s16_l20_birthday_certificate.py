#!/usr/bin/env python3
"""Swarm 2026-12-16, lane 20, task 4: a randomized per-prime test for the depth-five excess.

STATUS OF WHAT THIS SCRIPT ESTABLISHES: statistical evidence produced with a pseudo-random
generator.  It is NOT a proof of any bound at any prime, and it is not a deterministic
certificate.  The error bound below is a theorem about independent uniform samples.

Setting.  p prime, n = 2^t | p - 1, mu_n the subgroup of order n, k the depth.
  r_k(v)   = #{x in mu_n^k : x_1 + ... + x_k = v}
  T_k      = sum_v r_k(v)^2                     (the depth-k additive energy)
  E_k      = T_k - (characteristic-zero count)  (the wraparound excess; Lean: `excAt`)

The test.  Draw N independent uniform k-tuples from mu_n^k, form S = x_1 + ... + x_k and the
rotation invariant I = S^n in F_p.  PASS iff the N invariants are pairwise distinct.

Facts used (proved in the report, section "Task 4"):
  (F1) For S, S' != 0:  S^n = S'^n  iff  S' is in mu_n * S.  Hence the collision probability of
       two independent invariants is exactly
           q = ( n*T_k - (n-1)*r_k(0)^2 ) / n^(2k).
       Part A checks this identity exactly on small cases.
  (F2) For ANY distribution with collision probability q, N independent samples are pairwise
       distinct with probability at most
           2 * exp( - N^2 q / (2 (1 + N sqrt(q))) ).
       (Poissonise: P = prod_i (1 + lam pi_i) e^{-lam pi_i} <= exp(-sum (lam pi_i)^2 / (2(1+lam pi_i))),
        max pi_i <= sqrt(q); de-Poissonise with lam = N and P(Poisson(N) <= N) >= 1/2.)
       Part A compares this bound with empirical pass rates.
  (F3) At production shape (n = 2^30, p >= 2^41) the in-tree Stepanov bound r_2(c) <= 2^24
       (c != 0) gives r_5(0) <= 2^24 (n^3 + n^2), so r_5(0)^2 < 2^228.001.

Consequence for k = 5, n = 2^30: if E_5(p) >= theta then q >= n (theta - 2^228.001) / n^10,
and the test passes with probability at most the (F2) bound.  Part B runs the test at the two
designated length-2^30 primes and at the BLS12-381 scalar field and prints that bound for
theta = 2^229 (the hypothesis `h5` of `_S16L20DepthFiveSixAlmostAllPrimes.lean`) and for
theta = 2^235 (about the whole depth-five budget).

Usage:  python3 s16_l20_birthday_certificate.py [log2N=27] [procs=4]
"""
import math
import sys
import time
from fractions import Fraction
from multiprocessing import Pool

import numpy as np

OUT = []


def P(s=""):
    print(s, flush=True)
    OUT.append(s)


def pass_bound(N, q):
    """(F2): upper bound for P(N iid samples pairwise distinct) at collision probability q."""
    return 2.0 * math.exp(-(N * N * q) / (2.0 * (1.0 + N * math.sqrt(q))))


# ----------------------------------------------------------------------------------------
# Part A: exact validation on small cases
# ----------------------------------------------------------------------------------------

def subgroup(p, n):
    for a in range(2, p):
        z = pow(a, (p - 1) // n, p)
        if pow(z, n // 2, p) == p - 1:
            return z, [pow(z, j, p) for j in range(n)]
    raise ValueError


def rk_array(p, mu, k):
    r = np.zeros(p, dtype=object)
    r[0] = 1
    for _ in range(k):
        s = np.zeros(p, dtype=object)
        for x in mu:
            s += np.roll(r, x)
        r = s
    return r


def part_a():
    P("## Part A: exact validation of (F1) and Monte Carlo comparison with (F2)")
    P("# columns: n k p | T_k  r_k(0) | q from the class distribution == (nT-(n-1)r0^2)/n^{2k} |"
      " for two sample sizes N: empirical pass rate over 20000 trials and bound (F2) | rate <= bound")
    rng = np.random.default_rng(20261216)
    all_ok = True
    for n, primes in ((16, (17, 97, 113, 193, 257, 337, 1153)), (32, (97, 193, 257, 353, 449, 577, 1153))):
        for k in (2, 3):
            for p in primes:
                z, mu = subgroup(p, n)
                r = rk_array(p, mu, k)
                T = int(sum(int(c) * int(c) for c in r))
                r0 = int(r[0])
                # exact class distribution of I = v^n
                mass = {}
                for v in range(p):
                    if r[v]:
                        I = pow(v, n, p)
                        mass[I] = mass.get(I, 0) + int(r[v])
                assert sum(mass.values()) == n ** k
                q_class = Fraction(sum(m * m for m in mass.values()), n ** (2 * k))
                q_formula = Fraction(n * T - (n - 1) * r0 * r0, n ** (2 * k))
                ok1 = q_class == q_formula
                # Monte Carlo: N with N*sqrt(q) about 5 and about 9 (bound (F2) is then < 1)
                q = float(q_formula)
                mu_arr = np.array(mu, dtype=np.int64)
                inv_tab = np.array([pow(v, n, p) for v in range(p)], dtype=np.int64)
                trials = 20000
                cells = []
                ok2 = True
                for target in (5.0, 9.0):
                    N = max(2, int(round(target / math.sqrt(q))))
                    idx = rng.integers(0, n, size=(trials, N, k))
                    S = mu_arr[idx].sum(axis=2) % p
                    I = np.sort(inv_tab[S], axis=1)
                    passed = int(np.sum(np.all(I[:, 1:] != I[:, :-1], axis=1)))
                    rate = passed / trials
                    bnd = pass_bound(N, q)
                    ok2 = ok2 and rate <= bnd
                    cells.append("N=%3d rate %.5f bound %.5f" % (N, rate, min(bnd, 1.0)))
                all_ok = all_ok and ok1 and ok2
                P("%3d %d %5d | %9d %6d | %-5s q=%.6f | %s | %s" %
                  (n, k, p, T, r0, ok1, q, " ; ".join(cells), ok2))
    P("# Part A all checks passed: %s" % all_ok)
    assert all_ok
    P()


# ----------------------------------------------------------------------------------------
# Part B: production runs
# ----------------------------------------------------------------------------------------

T_BITS = 30
N_SUB = 1 << T_BITS
HALF = 15
MASK = (1 << HALF) - 1

_G = {}


def _init(p, zeta, k):
    lo = [1] * (1 << HALF)
    for j in range(1, 1 << HALF):
        lo[j] = lo[j - 1] * zeta % p
    zh = pow(zeta, 1 << HALF, p)
    hi = [1] * (1 << HALF)
    for j in range(1, 1 << HALF):
        hi[j] = hi[j - 1] * zh % p
    _G.update(p=p, lo=lo, hi=hi, k=k)


def _chunk(args):
    seed, c, m = args
    p, lo, hi, k = _G["p"], _G["lo"], _G["hi"], _G["k"]
    rng = np.random.default_rng([seed, c])
    e = rng.integers(0, N_SUB, size=(m, k), dtype=np.int64)
    el = (e & MASK).tolist()
    eh = (e >> HALF).tolist()
    out = np.empty(m, dtype=np.uint64)
    zeros = 0
    M64 = (1 << 64) - 1
    for i in range(m):
        a = el[i]
        b = eh[i]
        s = 0
        for j in range(k):
            s += lo[a[j]] * hi[b[j]] % p
        s %= p
        if s == 0:
            zeros += 1
        out[i] = pow(s, N_SUB, p) & M64
    return c, out, zeros


def full_invariant(p, zeta, k, seed, c, m, i):
    rng = np.random.default_rng([seed, c])
    e = rng.integers(0, N_SUB, size=(m, k), dtype=np.int64)
    s = sum(pow(zeta, int(x), p) for x in e[i]) % p
    return pow(s, N_SUB, p)


def run_prime(name, p, zeta, k, log2N, procs, seed):
    assert (p - 1) % N_SUB == 0 and pow(zeta, N_SUB // 2, p) == p - 1
    N = 1 << log2N
    m = 1 << 18
    nchunks = N // m
    t0 = time.time()
    vals = np.empty(N, dtype=np.uint64)
    zeros = 0
    with Pool(procs, initializer=_init, initargs=(p, zeta, k)) as pool:
        for c, out, z in pool.imap_unordered(_chunk, [(seed, c, m) for c in range(nchunks)], chunksize=1):
            vals[c * m:(c + 1) * m] = out
            zeros += z
    sv = np.sort(vals)
    dup = np.nonzero(sv[1:] == sv[:-1])[0]
    dupvals = sv[dup]
    del sv
    true_coll = 0
    for h in dupvals.tolist():
        # resolve 64-bit coincidences with the full invariants
        idxs = np.nonzero(vals == np.uint64(h))[0].tolist()
        full = [full_invariant(p, zeta, k, seed, i // m, m, i % m) for i in idxs]
        true_coll += len(full) - len(set(full))
    el = time.time() - t0
    P("%s: p = %d (log2 p = %.2f), depth %d, N = 2^%d samples, seed %d" % (name, p, math.log2(p), k, log2N, seed))
    P("   zero sums: %d;  64-bit hash coincidences: %d;  true invariant collisions: %d;  %s  (%.0f s)" %
      (zeros, len(dup), true_coll, "PASS" if true_coll == 0 else "FAIL", el))
    return true_coll == 0


def part_b(log2N, procs):
    P("## Part B: production runs, n = 2^30, depth 5")
    N = 1 << log2N
    n = N_SUB
    R0sq = (2 ** 24 * (n ** 3 + n ** 2)) ** 2
    P("# (F3) r_5(0)^2 <= (2^24 (n^3+n^2))^2 = 2^%.6f" % math.log2(R0sq))
    for lt in (229, 235):
        theta = 1 << lt
        q = Fraction(n * (theta - R0sq), n ** 10)
        qf = float(q)
        P("# if E_5(p) >= 2^%d then q >= 2^%.3f, and P(PASS with N = 2^%d iid samples) <= %.3e"
          % (lt, math.log2(qf), log2N, pass_bound(N, qf)))
    P("# heuristic value at a typical prime: q ~ n (945 n^5 + n^10/p) / n^10, i.e. about 2^-110 to 2^-128")
    primes = [
        ("first designated prime (PrizeShapePrimeP30.P, g)",
         365375409332725729550921208179070755120141565953,
         303645430271030343624574566109998498685964493478),
        ("second designated prime (PrizeShapePrimeP30Second.P, g)",
         730750818665451459101842416358141509841924915201,
         192152681249815148642741928588691886362054863855),
    ]
    bls = 52435875175126190479447740508185965837690552500527637822603658699938581184513
    for a in range(2, 100):
        z = pow(a, (bls - 1) // N_SUB, bls)
        if pow(z, N_SUB // 2, bls) == bls - 1:
            primes.append(("BLS12-381 scalar field (zeta = %d^((p-1)/2^30))" % a, bls, z))
            break
    ok = True
    for i, (name, p, z) in enumerate(primes):
        ok = run_prime(name, p, z, 5, log2N, procs, 20261216 + i) and ok
    P("# all production runs PASS: %s" % ok)
    P("# Reading: under the alternative E_5(p) >= 2^229 a PASS has probability at most the bound")
    P("# printed above FOR INDEPENDENT UNIFORM SAMPLES.  The samples here come from numpy's PCG64,")
    P("# so this is statistical evidence and not a proof.  It says nothing about depth six or deeper.")


def main():
    log2N = int(sys.argv[1]) if len(sys.argv) > 1 else 27
    procs = int(sys.argv[2]) if len(sys.argv) > 2 else 4
    P("# s16_l20_birthday_certificate: randomized test for the depth-five excess (NOT a proof)")
    part_a()
    part_b(log2N, procs)
    with open(__file__.replace("s16_l20_birthday_certificate.py", "_out_s16_l20_birthday_certificate.txt"), "w") as f:
        f.write("\n".join(OUT) + "\n")


if __name__ == "__main__":
    main()
