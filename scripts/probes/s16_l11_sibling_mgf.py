#!/usr/bin/env python3
"""S16 lane 11, second pass: does the random-energy-model (REM) prediction for the maximum
Gauss period, including its second-order term, survive a p-sweep, and what does the sibling
exponential-moment factorisation along the 2-power tower look like?

Setting: p prime, n = 2^k | p - 1, d = (p-1)/n, eta_b = sum_{x in mu_n} e_p(bx) (real),
M = max_b |eta_b|.  Reference model (iid cosine model): d independent copies of
S = sum_{j<n/2} 2 cos(U_j), U_j uniform; G(x) = P(S > x) (saddlepoint, validated in
s16_l11_brw_rem.py against Fourier inversion); u = 2 d G(M) is Exp(1) under the REM.

Modes
  drift   Part A.  Re-analyses the 1,464 rows (n >= 64) recorded in
          _out_s16_l11_brw_rem_full.txt.  The second-order term of the maximum of N
          Gaussian-like variables of variance s^2 is
              M = s ( sqrt(2L) - kappa * log(L) / sqrt(2L) + O(1/sqrt L) ),  L = log N,
          with kappa = 1/2 for independent variables (REM) and kappa = 3/2 for a branching
          random walk / log-correlated field (Bramson).  Since u = 2 d G(M) already contains
          the exact REM law, log u = -gamma + (kappa - 1/2) log L + O(1) per prime, so
              kappa_hat = 1/2 + sum_i (log u_i + gamma) log L_i / sum_i (log L_i)^2
          (least squares through the origin; standard error (pi/sqrt 6)/sqrt(sum (log L_i)^2)
          since Var(log Exp(1)) = pi^2/6).  Also: slope of log u against log L with a free
          intercept per n (REM: 0, BRW: 1).
  extend  Part B.  New cells further out in p (beta = log p / log n up to 5.5, d up to 2^27),
          same statistics as s16_l11_brw_rem.py (imported).
  mgf     Part C.  Sibling exponential-moment factorisation along the tower.  For every level
          m = 2, 4, ..., n and lambda in a grid, Z_m(lam) = mean over b in F_p^* of
          exp(lam eta^{(m)}_b); the iid value is I_0(2 lam)^{m/2}; the sibling ratio is
          rho_m = Z_{2m} / Z_m^2 (= 1 iff the two children A_b = eta^{(m)}_b,
          B_b = eta^{(m)}_{b zeta} have factorising exponential moment).  Exact identity
          (telescoping, Lean: _S16L11SiblingMGFTelescoping.lean):
              Z_n = Z_2^{n/2} * prod_{m=2,4,..,n/2} rho_m^{n/(2m)}.
          The script checks the identity numerically and reports which levels carry the
          excess log Z_n - (n/2) log I_0(2 lam).

All period arithmetic is double precision (cosines), with Sum eta = -1 and
Sum eta^2 = p - n asserted per prime as in s16_l11_brw_rem.py; exponential sums are
accumulated in long double.
Usage: python3 s16_l11_sibling_mgf.py [drift|extend|mgf]
"""
import ctypes
import math
import os
import re
import subprocess
import sys
import tempfile

import numpy as np
from scipy import special, stats

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
import s16_l11_brw_rem as base  # noqa: E402

GAMMA = 0.5772156649015329

C_SRC = r"""
#include <math.h>
#include <stdint.h>
#include <stdlib.h>
#include <omp.h>
typedef unsigned __int128 u128;
typedef uint64_t u64;
static inline u64 mulmod(u64 a, u64 b, u64 p) { return (u64)((u128)a * b % p); }
static u64 powmod(u64 a, u64 e, u64 p) {
  u64 r = 1; a %= p;
  while (e) { if (e & 1) r = mulmod(r, a, p); a = mulmod(a, a, p); e >>= 1; }
  return r;
}
/* For every level m = 2^l (l = 1..k, m <= n) and every lambda in lam[0..nl):
   out[(l-1)*nl + q] = sum over all b in F_p^* / mu_m of exp(lam[q] * eta^{(m)}_b),
   and out2 the same with exp(2 lam) is not needed.  Also s1[l-1] = sum eta^{(m)},
   s2[l-1] = sum (eta^{(m)})^2 over the (p-1)/m cosets. */
void tower_mgf(u64 p, u64 g, u64 n, u64 d, int nl, const double *lam, double *out,
               double *s1, double *s2) {
  u64 h = powmod(g, d, p);
  u64 half = n / 2;
  int k = 0; while ((1ULL << k) < n) k++;
  u64 *H = (u64 *)malloc(half * sizeof(u64));
  H[0] = 1;
  for (u64 j = 1; j < half; j++) H[j] = mulmod(H[j - 1], h, p);
  const double w = 6.283185307179586476925286766559 / (double)p;
  int nacc = k * nl;
  long double *acc = (long double *)calloc((size_t)nacc, sizeof(long double));
  long double *a1 = (long double *)calloc((size_t)k, sizeof(long double));
  long double *a2 = (long double *)calloc((size_t)k, sizeof(long double));
  #pragma omp parallel
  {
    double *buf = (double *)malloc(half * sizeof(double));
    long double *lacc = (long double *)calloc((size_t)nacc, sizeof(long double));
    long double *l1 = (long double *)calloc((size_t)k, sizeof(long double));
    long double *l2 = (long double *)calloc((size_t)k, sizeof(long double));
    #pragma omp for schedule(static)
    for (int64_t i = 0; i < (int64_t)d; i++) {
      u64 b = powmod(g, (u64)i, p);
      for (u64 j = 0; j < half; j++) buf[j] = 2.0 * cos(w * (double)mulmod(b, H[j], p));
      /* level m = 2: entries buf[s], s < n/2 (period of {+-1}).  level 2m from level m:
         L_{2m}[s] = L_m[s] + L_m[s + n/(2m)], s < n/(2m). */
      u64 cnt = half;  /* number of cosets of mu_m represented in this block: n/m */
      for (int l = 1; l <= k; l++) {
        if (l > 1) {
          u64 nc = cnt / 2;
          for (u64 s = 0; s < nc; s++) buf[s] = buf[s] + buf[s + nc];
          cnt = nc;
        }
        for (u64 s = 0; s < cnt; s++) {
          double x = buf[s];
          l1[l - 1] += x; l2[l - 1] += (long double)x * x;
          for (int q = 0; q < nl; q++) lacc[(l - 1) * nl + q] += expl((long double)lam[q] * x);
        }
      }
    }
    #pragma omp critical
    {
      for (int t = 0; t < nacc; t++) acc[t] += lacc[t];
      for (int t = 0; t < k; t++) { a1[t] += l1[t]; a2[t] += l2[t]; }
    }
    free(buf); free(lacc); free(l1); free(l2);
  }
  for (int t = 0; t < nacc; t++) out[t] = (double)acc[t];
  for (int t = 0; t < k; t++) { s1[t] = (double)a1[t]; s2[t] = (double)a2[t]; }
  free(acc); free(a1); free(a2); free(H);
}
"""


def build():
    tmp = tempfile.mkdtemp(prefix="s16l11mgf_")
    src = os.path.join(tmp, "t.c")
    lib = os.path.join(tmp, "t.so")
    with open(src, "w") as f:
        f.write(C_SRC)
    subprocess.check_call(["gcc", "-O3", "-march=native", "-fopenmp", "-shared", "-fPIC",
                           src, "-o", lib, "-lm"])
    L = ctypes.CDLL(lib)
    D = ctypes.POINTER(ctypes.c_double)
    L.tower_mgf.argtypes = [ctypes.c_uint64] * 4 + [ctypes.c_int, D, D, D, D]
    L.tower_mgf.restype = None
    return L


def emit(f, line):
    print(line)
    f.write(line + "\n")
    f.flush()


# ---------------- Part A ----------------

def drift(f):
    src = os.path.join(HERE, "_out_s16_l11_brw_rem_full.txt")
    rows = []
    for line in open(src):
        m = re.match(r"ROW n=(\d+) p=(\d+) d=(\d+) .*? u=(\S+) ", line)
        if not m:
            continue
        n, p, d, u = int(m.group(1)), int(m.group(2)), int(m.group(3)), float(m.group(4))
        if n >= 64 and u > 0:
            rows.append((n, p, d, u))
    emit(f, "PART A: drift of the REM statistic u = 2 d G(M) over the recorded p-sweep")
    emit(f, "   source: _out_s16_l11_brw_rem_full.txt, rows with n >= 64: %d" % len(rows))
    lu = np.array([math.log(r[3]) for r in rows])
    LL = np.array([math.log(math.log(r[2])) for r in rows])
    num = float(((lu + GAMMA) * LL).sum())
    den = float((LL * LL).sum())
    kap = 0.5 + num / den
    se = (math.pi / math.sqrt(6)) / math.sqrt(den)
    emit(f, "   second-order coefficient kappa_hat = %.3f +- %.3f   [REM 0.5, BRW 1.5]" % (kap, se))
    # free intercept per n, common slope
    ns = sorted(set(r[0] for r in rows))
    X = np.zeros((len(rows), len(ns) + 1))
    for i, r in enumerate(rows):
        X[i, ns.index(r[0])] = 1.0
        X[i, -1] = LL[i]
    coef, res, _, _ = np.linalg.lstsq(X, lu, rcond=None)
    resid = lu - X @ coef
    s2 = float(resid @ resid) / (len(rows) - X.shape[1])
    cov = s2 * np.linalg.inv(X.T @ X)
    emit(f, "   slope of log u on log log d, intercept per n: %.3f +- %.3f   [REM 0, BRW 1]" % (
        coef[-1], math.sqrt(cov[-1, -1])))
    for n in ns:
        sel = [i for i, r in enumerate(rows) if r[0] == n]
        emit(f, "   n=%d: primes=%d  log2 d in [%.1f, %.1f]  mean log u=%.3f (Exp(1): %.3f)  slope=%s" % (
            n, len(sel), min(math.log2(rows[i][2]) for i in sel), max(math.log2(rows[i][2]) for i in sel),
            float(lu[sel].mean()), -GAMMA,
            "%.3f" % np.polyfit(LL[sel], lu[sel], 1)[0]))
    # by beta bins
    for lo, hi in ((1.5, 2.5), (2.5, 3.5), (3.5, 4.5), (4.5, 6.0)):
        sel = [i for i, r in enumerate(rows) if lo <= math.log(r[1]) / math.log(r[0]) < hi]
        if sel:
            emit(f, "   beta in [%.1f,%.1f): primes=%d mean u=%.3f se=%.3f  mean log u=%.3f  KS p=%.3f" % (
                lo, hi, len(sel), float(np.mean([rows[i][3] for i in sel])),
                float(np.std([rows[i][3] for i in sel]) / math.sqrt(len(sel))),
                float(lu[sel].mean()), stats.kstest([rows[i][3] for i in sel], "expon").pvalue))
    emit(f, "   Predicted u inflation under BRW relative to REM: a factor log d = %.1f to %.1f." % (
        min(math.log(r[2]) for r in rows), max(math.log(r[2]) for r in rows)))


# ---------------- Part B ----------------

def extend(f):
    L = base.build_lib()
    emit(f, "PART B: new cells at p in [3*2^30, 2^32) (same statistics as s16_l11_brw_rem.py)")
    # p just below 2^32 keeps the fast 64-bit reduction path of the period kernel; this adds
    # beta = 5.33 at n = 64 (the recorded sweep stops at 5.0) and three new values of n.
    plan = [(64, 32, 60, 0), (64, 32, 40, 8), (128, 32, 40, 0), (512, 32, 30, 0),
            (2048, 32, 24, 0), (8192, 32, 16, 0)]
    allu = []
    for n, lp, cnt, J in plan:
        W = base.wick_counts(n, 10)
        ps = base.primes_in_progression(2 ** lp - 2 ** (lp - 2), n * 2 ** J, cnt)
        rows = []
        for p in ps:
            assert p < 2 ** 32
            r = base.analyse(L, n, p, max(J, 8), W)
            rows.append(r)
            f.write("ROW n=%d %s\n" % (n, " ".join(
                "%s=%s" % (k, ("%.6g" % v if isinstance(v, float) else v))
                for k, v in r.items() if k not in ("path", "cvar"))))
            f.flush()
            allu.append((n, r["d"], r["u"]))
        base.summarise("generic" if J == 0 else "tower(J>=%d)" % J, n, rows, f)
        f.flush()
    us = np.array([a[2] for a in allu])
    lu = np.log(us)
    LL = np.log(np.log([a[1] for a in allu]))
    kap = 0.5 + float(((lu + GAMMA) * LL).sum() / (LL * LL).sum())
    se = (math.pi / math.sqrt(6)) / math.sqrt(float((LL * LL).sum()))
    emit(f, "PART B pooled: N=%d mean u=%.3f se=%.3f KS p=%.3f mean log u=%.3f  kappa_hat=%.3f +- %.3f" % (
        len(us), us.mean(), us.std() / math.sqrt(len(us)), stats.kstest(us, "expon").pvalue,
        lu.mean(), kap, se))


# ---------------- Part C ----------------

def mgf(f):
    L = build()
    emit(f, "PART C: sibling exponential-moment factorisation along the tower")
    emit(f, "   columns: level m, log(Z_m / I0^{m/2}) (excess at level m), log rho_m (sibling "
            "ratio Z_2m/Z_m^2), weight n/(2m) of rho_m in the telescoping identity")
    plan = [(64, 20, 3), (64, 26, 3), (64, 31, 3), (256, 22, 2), (256, 28, 2), (256, 32, 2),
            (1024, 26, 2), (1024, 32, 2)]
    for n, lp, cnt in plan:
        ps = base.primes_in_progression(2 ** lp, n, cnt)
        for p in ps:
            g = base.primitive_root(p)
            d = (p - 1) // n
            Lg = math.log(d)
            lam_c = math.sqrt(2 * Lg / n)  # saddle point for x = sqrt(2 n log d)
            lams = [0.5 * lam_c, lam_c, -lam_c, 1.5 * lam_c]
            k = int(math.log2(n))
            lam_arr = (ctypes.c_double * len(lams))(*lams)
            out = (ctypes.c_double * (k * len(lams)))()
            s1 = (ctypes.c_double * k)()
            s2 = (ctypes.c_double * k)()
            L.tower_mgf(p, g, n, d, len(lams), lam_arr, out, s1, s2)
            for l in range(1, k + 1):
                m = 2 ** l
                assert abs(s1[l - 1] + 1) < 1e-6 * math.sqrt(p * m), (p, m, s1[l - 1])
                assert abs(s2[l - 1] - (p - m)) < 1e-7 * p, (p, m, s2[l - 1])
            emit(f, "PRIME n=%d p=%d log2p=%.1f d=%d beta=%.2f lam_c=%.4f" % (
                n, p, math.log2(p), d, math.log(p) / math.log(n), lam_c))
            for q, lam in enumerate(lams):
                logZ = []
                for l in range(1, k + 1):
                    m = 2 ** l
                    Z = out[(l - 1) * len(lams) + q] / ((p - 1) / m)
                    logZ.append(math.log(Z))
                logI = math.log(special.iv(0, 2 * lam))
                exc = [logZ[l - 1] - (2 ** l / 2) * logI for l in range(1, k + 1)]
                logrho = [logZ[l + 1] - 2 * logZ[l] for l in range(0, k - 1)]
                # telescoping identity: log Z_n = (n/2) log Z_2 + sum_l (n / 2^{l+1}) log rho_{2^l}
                tele = (n / 2) * logZ[0] + sum((n / 2 ** (l + 2)) * logrho[l] for l in range(k - 1))
                contrib = [(n / 2 ** (l + 2)) * logrho[l] for l in range(k - 1)]
                emit(f, "   lam=%+.4f  excess log(Z_n/I0^{n/2})=%+.3e  telescoping check %.1e  "
                        "base excess (n/2)log(Z_2/I0)=%+.2e" % (
                            lam, exc[-1], abs(tele - logZ[-1]), (n / 2) * exc[0]))
                emit(f, "      weighted log rho by level m=2..n/2: " + " ".join(
                    "%+.1e" % c for c in contrib))


def main():
    mode = sys.argv[1] if len(sys.argv) > 1 else "drift"
    os.environ.setdefault("OMP_NUM_THREADS", "8")
    outp = os.path.join(HERE, "_out_s16_l11_sibling_mgf_%s.txt" % mode)
    with open(outp, "w") as f:
        {"drift": drift, "extend": extend, "mgf": mgf}[mode](f)
    print("wrote", outp)


if __name__ == "__main__":
    main()
