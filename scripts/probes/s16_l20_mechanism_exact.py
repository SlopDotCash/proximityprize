#!/usr/bin/env python3
"""Lane 20 (swarm 2026-12-16), task 1: exact check of the prime-averaged resultant bound.

Objects.  n = 2^t, m = n/2, Phi_n = X^m + 1.  For a prime p = 1 (mod n) and a primitive n-th root
w mod p, T_k(p) = #{(x,y) in mu_n^k x mu_n^k : sum x = sum y in F_p}.  A tuple of exponents (a,b)
gives the integer polynomial A = sum X^{a_i} - sum X^{b_i}, reduced mod Phi_n to a vector
c in Z^m (c = sum of 2k signed unit vectors).  The tuple is *exceptional* when c != 0 and
A(w) = 0 mod p.  E_k(p) = T_k(p) - W_k(n), W_k = #{c = 0} the characteristic-zero count.

Claims checked here, all on exact integer data:

 (M)  multiplicity: p^j | N(c) = Res(Phi_n, A) where j = #{primitive roots of p at which A
      vanishes}; hence   (n/2) E_k(p) = sum_c mult(c) j_p(c) <= sum_c mult(c) v_p(N(c)).
 (L)  ledger:  sum_{p in S} (n/2) E_k(p) ln p <= sum_{c != 0} mult(c) ln|N(c)|  for every set S of
      primes = 1 (mod n).
 (B)  the three forms of the right-hand side, per ordered tuple and per root:
          crude   ln(2k)                 (|A(zeta)| <= 2k)
          Jensen  ln(2k)/2               (mean of |A(zeta)|^2 over roots and tuples is 2k)
          exact   mu_k(n) = mean_c (2/n) ln|N(c)|   -> Mahler measure m(x_1+...+x_{2k})
 (H)  the heuristic  sum_{p in [P,2P)} E_k(p) ~ n^{2k} sum 1/p,  i.e. the log-mass that the
      ledger assigns to one dyadic range is about ln 2 per tuple and root-orbit, against the
      total (n/2) mu_k(n).  The ratio is the loss of the averaged bound.
 (T)  the tail of E_k(p) over a dyadic range against Markov.

Usage: python3 s16_l20_mechanism_exact.py [quick]
Output is deterministic (no randomness except a seeded Monte-Carlo estimate of mu_k(64)).
"""
import math
import sys
import time
from collections import defaultdict
from multiprocessing import Pool

import numpy as np

QUICK = len(sys.argv) > 1 and sys.argv[1] == "quick"


# ----------------------------------------------------------------------------- primes
def is_prime(n):
    if n < 2:
        return False
    for q in (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37):
        if n % q == 0:
            return n == q
    d, s = n - 1, 0
    while d % 2 == 0:
        d //= 2
        s += 1
    for a in (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37):
        x = pow(a, d, n)
        if x in (1, n - 1):
            continue
        for _ in range(s - 1):
            x = x * x % n
            if x == n - 1:
                break
        else:
            return False
    return True


def primes_ap(lo, hi, n):
    """primes p = 1 (mod n) with lo <= p < hi"""
    t0 = (lo - 1 + n - 1) // n
    out = []
    p = 1 + n * t0
    while p < hi:
        if is_prime(p):
            out.append(p)
        p += n
    return out


def prim_root(p, n):
    g = 2
    while True:
        w = pow(g, (p - 1) // n, p)
        if pow(w, n // 2, p) == p - 1:
            return w
        g += 1


# ----------------------------------------------------------------------------- energies
def W(n, k):
    return {2: 3 * n * n - 3 * n, 3: 15 * n ** 3 - 45 * n ** 2 + 40 * n}[k]


def energies(args):
    p, n = args
    w = prim_root(p, n)
    mu = np.array([pow(w, i, p) for i in range(n)], dtype=np.int64)
    s2 = ((mu[:, None] + mu[None, :]) % p).ravel()
    _, c2 = np.unique(s2, return_counts=True)
    T2 = int((c2.astype(np.int64) ** 2).sum())
    s3 = ((s2[:, None] + mu[None, :]) % p).ravel()
    _, c3 = np.unique(s3, return_counts=True)
    T3 = int((c3.astype(np.int64) ** 2).sum())
    return p, T2 - W(n, 2), T3 - W(n, 3)


# ----------------------------------------------------------------------------- norms
def norm_exact(c):
    """N_{Q(zeta_{2m})/Q} of sum c_i zeta^i, exact, by the quadratic tower."""
    a = list(c)
    m = len(a)
    while m > 1:
        # b(X) = a(X) a(-X) mod X^m + 1 ; only even powers survive
        b = [0] * m
        for i, ai in enumerate(a):
            if ai == 0:
                continue
            for j, aj in enumerate(a):
                if aj == 0:
                    continue
                v = ai * aj * (-1 if j & 1 else 1)
                e = i + j
                if e >= m:
                    e -= m
                    v = -v
                b[e] += v
        assert all(b[i] == 0 for i in range(1, m, 2))
        a = b[0::2]
        m //= 2
    return a[0]


def vector_census(n, k):
    """dict c -> number of ordered (a,b) in (Z/n)^k x (Z/n)^k with reduced pattern c."""
    m = n // 2
    cur = {tuple([0] * m): 1}
    for _ in range(2 * k):
        nxt = defaultdict(int)
        for c, mult in cur.items():
            l = list(c)
            for j in range(m):
                for sg in (1, -1):
                    l[j] += sg
                    nxt[tuple(l)] += mult
                    l[j] -= sg
        cur = nxt
    return cur


def lognorm_float(C, m):
    """sum over odd j of ln|A(zeta^j)| for the rows of C (float)."""
    j = 2 * np.arange(m) + 1
    V = np.exp(1j * np.pi * np.outer(j, np.arange(m)) / m)  # V[j,i] = zeta^{(2j+1) i}
    vals = C @ V.T
    return np.log(np.abs(vals)).sum(axis=1)


def mahler_linear(N, steps=400000, tmax=4000.0):
    """m(x_1+...+x_N) = int_0^inf (J0(t) - J0(t)^N)/t dt, by the series/asymptotic J0."""
    # use mpmath for accuracy
    import mpmath as mp
    mp.mp.dps = 20
    f = lambda t: (mp.besselj(0, t) - mp.besselj(0, t) ** N) / t
    # integrand ~ J0(t)/t at infinity; integrate piecewise over zeros spacing
    return float(mp.quadosc(f, [0, mp.inf], omega=1)) if N > 2 else 0.0


_FCACHE = {}


def factor_small(N):
    N = abs(N)
    if N not in _FCACHE:
        from sympy import factorint
        _FCACHE[N] = dict(factorint(N))
    return _FCACHE[N]


# ----------------------------------------------------------------------------- main
def main():
    out = []

    def P(*a):
        s = " ".join(str(x) for x in a)
        print(s, flush=True)
        out.append(s)

    P("# s16_l20_mechanism_exact: exact check of the prime-averaged resultant bound")
    P("# quick =", QUICK)

    # ---- (B) the three forms of the right-hand side
    P("\n## (B) per-tuple, per-root log-norm budget  mu_k(n) = mean over ordered tuples of (2/n) ln|N|")
    P("# (tuples with c = 0 contribute 0; 'frac0' is their proportion = W_k/n^{2k})")
    P("%4s %2s %12s %10s %10s %10s %10s %10s" % ("n", "k", "W_k", "frac0", "mu_k(n)", "Jensen", "crude", "maxlnN/m"))
    census = {}
    mu_exact = {}
    for n in (16, 32):
        for k in (2, 3):
            t0 = time.time()
            cen = vector_census(n, k)
            m = n // 2
            tot = sum(cen.values())
            assert tot == n ** (2 * k)
            w0 = cen[tuple([0] * m)]
            assert w0 == W(n, k), (n, k, w0, W(n, k))
            keys = [c for c in cen if any(c)]
            C = np.array(keys, dtype=np.float64)
            mult = np.array([cen[c] for c in keys], dtype=np.float64)
            ln = lognorm_float(C, m)
            mu = float((mult * ln).sum()) / tot / m
            # second moment check: mean of |A(zeta)|^2 = mean of ||c||_2^2 = 2k
            sq = float((mult * (C ** 2).sum(axis=1)).sum()) / tot
            assert abs(sq - 2 * k) < 1e-9, sq
            mu_exact[(n, k)] = mu
            census[(n, k)] = cen
            P("%4d %2d %12d %10.3e %10.6f %10.6f %10.6f %10.6f   (%d distinct c, %.1fs)"
              % (n, k, w0, w0 / tot, mu, 0.5 * math.log(2 * k), math.log(2 * k), ln.max() / m,
                 len(keys), time.time() - t0))
    # n = 64: Monte Carlo (seeded)
    rng = np.random.default_rng(20261216)
    for k in (2, 3):
        n, m = 64, 32
        S = 200000 if QUICK else 2000000
        idx = rng.integers(0, m, size=(S, 2 * k))
        sg = rng.integers(0, 2, size=(S, 2 * k)) * 2 - 1
        C = np.zeros((S, m))
        for t in range(2 * k):
            np.add.at(C, (np.arange(S), idx[:, t]), sg[:, t])
        nz = np.abs(C).sum(axis=1) > 0
        ln = np.zeros(S)
        ln[nz] = lognorm_float(C[nz], m)
        mu = ln.sum() / S / m
        se = ln.std() / math.sqrt(S) / m
        mu_exact[(n, k)] = mu
        P("%4d %2d %12d %10.3e %10.6f %10.6f %10.6f %10s   (Monte Carlo, %d samples, s.e. %.1e)"
          % (n, k, W(n, k), 1 - nz.mean(), mu, 0.5 * math.log(2 * k), math.log(2 * k), "-", S, se))
    P("# limit n -> infinity: Mahler measure m(x_1+...+x_{2k}) = int_0^inf (J0(t)-J0(t)^{2k}) dt/t")
    try:
        for N in (4, 6, 10, 12, 14, 16):
            P("#   m(x_1+..+x_%d) = %.6f   (ln(%d)/2 = %.6f, (ln %d - gamma)/2 = %.6f)"
              % (N, mahler_linear(N), N, 0.5 * math.log(N), N, 0.5 * (math.log(N) - 0.5772156649)))
    except Exception as e:  # mpmath missing or quadrature trouble: not load-bearing
        P("#   (Mahler integral skipped: %r)" % (e,))

    # ---- exact energies over dyadic ranges
    plan = {16: (5, 24), 32: (6, 24), 64: (7, 22)}
    if QUICK:
        plan = {16: (5, 16), 32: (6, 15), 64: (7, 13)}
    data = {}
    with Pool(4) as pool:
        for n, (j0, j1) in plan.items():
            t0 = time.time()
            ps = primes_ap(1 << j0, 1 << j1, n)
            res = pool.map(energies, [(p, n) for p in ps], chunksize=64)
            data[n] = res
            P("\n# n = %d: %d primes = 1 (mod n) in [2^%d, 2^%d), %.0fs" % (n, len(ps), j0, j1, time.time() - t0))
            assert all(e2 >= 0 and e3 >= 0 for _, e2, e3 in res)
            assert all(e2 % n == 0 and e3 % n == 0 for _, e2, e3 in res), "rotation symmetry"

    # ---- (M) multiplicity and exact valuation accounting, n = 16 (k = 2, 3) and n = 32 (k = 2)
    P("\n## (M) multiplicity p^j | N(c): exact valuation accounting")
    P("# for every prime p in the sweep:  (n/2) E_k(p)  vs  V_k(p) = sum_c mult(c) v_p(N(c))")
    for (n, k) in ((16, 2), (16, 3), (32, 2)) + (() if QUICK else ((32, 3),)):  # (32,3): 1.6M vectors
        m = n // 2
        cen = census[(n, k)]
        V = defaultdict(int)
        lnN_total = 0.0
        ln_split = 0.0
        ln_two = 0.0
        for c, mult in cen.items():
            if not any(c):
                continue
            N = abs(norm_exact(c))
            assert N > 0
            lnN_total += mult * math.log(N)
            for q, e in factor_small(N).items():
                if q % n == 1:
                    V[q] += mult * e
                    ln_split += mult * e * math.log(q)
                elif q == 2:
                    ln_two += mult * e * math.log(2)
        kidx = 1 if k == 2 else 2
        eq = strict = 0
        worst = None
        for row in data[n]:
            p = row[0]
            lhs = m * row[kidx]
            rhs = V.get(p, 0)
            assert lhs <= rhs, ("multiplicity bound violated", n, k, p, lhs, rhs)
            if lhs == rhs:
                eq += 1
            else:
                strict += 1
                if worst is None or rhs - lhs > worst[1] - worst[0]:
                    worst = (lhs, rhs, p)
        seen = {row[0] for row in data[n]}
        hi = 1 << plan[n][1]
        missing = [q for q in V if q not in seen and q < hi and q >= (1 << plan[n][0])]
        assert not missing, missing
        beyond = sorted(q for q in V if q >= hi)
        tot = n ** (2 * k)
        P("n=%d k=%d: (n/2)E_k(p) <= V_k(p) at all %d primes; equality at %d, strict at %d%s"
          % (n, k, len(data[n]), eq, strict,
             "" if worst is None else " (largest gap at p=%d: %d < %d, a prime with v_P(A) >= 2)" % (worst[2], worst[0], worst[1])))
        P("      log-norm mass per tuple: total %.4f = split primes %.4f + prime 2 %.4f + non-split odd %.4f"
          % (lnN_total / tot, ln_split / tot, ln_two / tot, (lnN_total - ln_split - ln_two) / tot))
        P("      split primes carrying mass: %d in total, %d beyond the sweep (largest %s)"
          % (len(V), len(beyond), beyond[-1] if beyond else "-"))
        lhs_all = sum(m * row[kidx] * math.log(row[0]) for row in data[n])
        P("      ledger (L): sum_p (n/2)E_k(p) ln p over the sweep = %.6e <= sum_c mult ln|N| = %.6e  (ratio %.4f)"
          % (lhs_all, lnN_total, lhs_all / lnN_total))
        assert lhs_all <= lnN_total * (1 + 1e-12)

    # ---- (L),(H),(T) per dyadic range
    P("\n## (L),(H),(T) per dyadic range [2^j, 2^{j+1})")
    P("# cols: j, #primes, mean E_k, heuristic mean n^{2k}<1/p>, ratio; mass = sum (n/2)E ln p / n^{2k}")
    P("#       (heuristic ln 2 = 0.6931); bound_exact = n^{2k} mu_k / (ln 2^j) / #primes; loss = bound/mean;")
    P("#       tail: fraction of primes with E=0, max E / mean E, and Markov check at T = 8*mean")
    for n in plan:
        m = n // 2
        for k, kidx in ((2, 1), (3, 2)):
            P("\n### n = %d, k = %d  (n^{2k} = %d, W_k = %d, mu_k(n) = %.5f)" % (n, k, n ** (2 * k), W(n, k), mu_exact[(n, k)]))
            P("%3s %7s %14s %14s %7s %8s %14s %9s %7s %9s %12s" %
              ("j", "#p", "mean E", "heur mean", "ratio", "mass", "bound_exact", "loss", "P(E=0)", "max/mean", "#>=8mean"))
            for j in range(plan[n][0], plan[n][1]):
                rows = [r for r in data[n] if (1 << j) <= r[0] < (1 << (j + 1))]
                if not rows:
                    continue
                E = np.array([r[kidx] for r in rows], dtype=np.float64)
                ps = np.array([r[0] for r in rows], dtype=np.float64)
                mean = E.mean()
                heur = n ** (2 * k) * (1.0 / ps).mean()
                mass = float((m * E * np.log(ps)).sum()) / n ** (2 * k)
                bexact = n ** (2 * k) * mu_exact[(n, k)] / (j * math.log(2)) / len(rows)
                # the bound must hold: sum_p E ln p <= n^{2k} mu  (per root: divide by m)
                assert float((E * np.log(ps)).sum()) <= n ** (2 * k) * mu_exact[(n, k)] * (1 + 2e-2), (n, k, j)
                loss = bexact / mean if mean > 0 else float("inf")
                pz = float((E == 0).mean())
                mx = E.max() / mean if mean > 0 else 0.0
                big = int((E >= 8 * mean).sum()) if mean > 0 else 0
                # Markov: #{E >= T} <= sum E / T = #p/8
                assert big <= len(rows) / 8 + 1e-9
                P("%3d %7d %14.2f %14.2f %7.3f %8.4f %14.2f %9.2f %7.3f %9.2f %7d/%d" %
                  (j, len(rows), mean, heur, mean / heur if heur else 0, mass, bexact, loss, pz, mx, big, len(rows)))
            # total mass over the sweep against the budget
            rows = data[n]
            totmass = sum(m * r[kidx] * math.log(r[0]) for r in rows) / n ** (2 * k)
            P("# total mass over the sweep %.4f of the budget (n/2) mu_k = %.4f  (crude budget (n/2) ln 2k = %.4f)"
              % (totmass, m * mu_exact[(n, k)], m * math.log(2 * k)))

    with open(__file__.replace("s16_l20_mechanism_exact.py", "_out_s16_l20_mechanism_exact.txt"), "w") as f:
        f.write("\n".join(out) + "\n")


if __name__ == "__main__":
    main()
