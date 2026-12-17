#!/usr/bin/env python3
"""S16 lane 11 probe: is the Gauss-period family of mu_n a branching random walk (log-
correlated field) or a random-energy model (independent field) on the tree of cosets?

For n = 2^k and a prime p = 1 mod n the d = (p-1)/n periods

    eta_i = sum_{x in mu_n} cos(2 pi g^i x / p),      i = 0..d-1   (g a primitive root)

are computed in double precision (each is a sum of n/2 terms 2cos; the two exact checks
sum_i eta_i = -1 and sum_i eta_i^2 = p - n are asserted to 1e-7 relative).  The coset tree:
the parent of leaf i at level j (the coset of mu_{2^j n}) is the class of i mod d/2^j, and
its period is the sum of its 2^j leaves.

Reference model ("iid cosine model"): d independent copies of S = sum_{j<n/2} 2cos(U_j),
U_j independent uniform.  Its moments are the characteristic-zero relation counts W_r, and
its tail G(t) = P(S > t) is computed by the Lugannani-Rice saddlepoint formula (validated in
this script against a direct numerical Fourier inversion).

Per prime we record

  u      = 2 d G(M),  M = max_i |eta_i|.  Under the iid model u ~ Exp(1) (mean 1, median
           0.693).  A log-correlated field with the same one-point law has its maximum
           lower by about log log d / sqrt(2 log d) standard deviations, i.e. u larger by
           the factor (log d)^{1} ("3/2 instead of 1/2" in the second-order term), which is
           between 6 and 23 in the range probed here.
  z_r    = (sum_i eta_i^{2r} - d W_r) / sqrt(d (W_{2r} - W_r^2)),  r = 2..5: the deviation of
           the DC-subtracted 2r-th moment from the iid model in units of the iid sampling
           noise.
  N4     = exact number of nontrivial solutions of x1 + x2 = x3 + x4 in mu_n (recovered
           from the fourth moment by rounding; the trivial count is 3n^2 - 3n).
  path   = for the maximising leaf, (P_j - eta_max) / sqrt((2^j - 1) n) for its ancestors
           j = 1..J: N(0,1) in the iid model; a branching random walk would have
           P_j close to 2^j * eta_max * (1 - j/Jtot)-type linear profiles instead.
  sib    = the sibling of the maximising leaf, in units of sqrt(n) (iid model: N(0,1)).
  lowq   = mean |eta|^{2q} / n^q for q = 1/4, 1/2, 3/4 against the iid-model value.
  cvar_j = 2^j * Var_over_nodes(mean of eta^2 over the 2^j leaves below a level-j node)
           / Var(S^2): equals 1 for independent leaves; a multiplicative chaos would keep
           the conditional variance non-concentrated (ratio growing like 2^j).
  twist  = max |D| / max |P| at level 2n (D the quadratic-twisted parent period).

Usage:  python s16_l11_brw_rem.py [quick|small|cluster|fermat|recheck|full]
Needs numpy, scipy, gcc (OpenMP).  Threads: OMP_NUM_THREADS (default 8).
"""
import ctypes
import math
import os
import subprocess
import sys
import tempfile
from fractions import Fraction

import numpy as np
from scipy import special, stats, integrate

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
/* eta[i] = sum_{j<n} cos(2 pi g^i h^j / p), h = g^d of order n (n even, so h^{n/2} = -1). */
void periods(u64 p, u64 g, u64 n, u64 d, double *eta) {
  u64 h = powmod(g, d, p);
  u64 half = n / 2;
  u64 *H = (u64 *)malloc(half * sizeof(u64));
  H[0] = 1;
  for (u64 j = 1; j < half; j++) H[j] = mulmod(H[j - 1], h, p);
  const double w = 6.283185307179586476925286766559 / (double)p;
  #pragma omp parallel
  {
    double *buf = (double *)malloc(half * sizeof(double));
    #pragma omp for schedule(static)
    for (int64_t i = 0; i < (int64_t)d; i++) {
      u64 b = powmod(g, (u64)i, p);
      if (p < 4294967296ULL) {
        for (u64 j = 0; j < half; j++) buf[j] = w * (double)((b * H[j]) % p);
      } else {
        for (u64 j = 0; j < half; j++) buf[j] = w * (double)mulmod(b, H[j], p);
      }
      double s = 0.0;
      for (u64 j = 0; j < half; j++) s += cos(buf[j]);
      eta[i] = 2.0 * s;
    }
    free(buf);
  }
  free(H);
}
"""


def build_lib():
    tmp = tempfile.mkdtemp(prefix="s16l11_")
    src = os.path.join(tmp, "periods.c")
    lib = os.path.join(tmp, "periods.so")
    with open(src, "w") as f:
        f.write(C_SRC)
    subprocess.check_call(["gcc", "-O3", "-march=native", "-fopenmp", "-shared", "-fPIC",
                           src, "-o", lib, "-lm"])
    L = ctypes.CDLL(lib)
    L.periods.argtypes = [ctypes.c_uint64] * 4 + [ctypes.POINTER(ctypes.c_double)]
    L.periods.restype = None
    return L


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


def prime_factors(n):
    f = []
    q = 2
    while q * q <= n:
        if n % q == 0:
            f.append(q)
            while n % q == 0:
                n //= q
        q += 1 if q == 2 else 2
    if n > 1:
        f.append(n)
    return f


def primitive_root(p):
    fac = prime_factors(p - 1)
    g = 2
    while not all(pow(g, (p - 1) // f, p) != 1 for f in fac):
        g += 1
    return g


def primes_in_progression(start, modulus, count, v2_exact=None):
    """First `count` primes p >= start with p = 1 mod modulus."""
    out = []
    p = start - start % modulus + 1
    if p < start:
        p += modulus
    while len(out) < count:
        if is_prime(p):
            out.append(p)
        p += modulus
    return out


# ---------- the iid cosine model ----------

def wick_counts(n, rmax):
    """W_r = E[S^{2r}], S = sum of n/2 iid 2cos(U): exact integers.  This is the number of
    characteristic-zero solutions of x_1 + ... + x_{2r} = 0 in the 2-power group mu_n."""
    k = n // 2
    # I_0(2 lam) = sum_m lam^{2m} / (m!)^2 ; raise to the k-th power as a series in lam^2
    base = [Fraction(1, math.factorial(m) ** 2) for m in range(rmax + 1)]
    res = [Fraction(1)] + [Fraction(0)] * rmax
    e = k
    cur = base[:]
    while e:
        if e & 1:
            res = [sum(res[i] * cur[m - i] for i in range(m + 1)) for m in range(rmax + 1)]
        cur = [sum(cur[i] * cur[m - i] for i in range(m + 1)) for m in range(rmax + 1)]
        e >>= 1
    W = [res[r] * math.factorial(2 * r) for r in range(rmax + 1)]
    assert all(w.denominator == 1 for w in W)
    return [int(w) for w in W]


def tail_lr(n, t):
    """Lugannani-Rice approximation to P(S > t), S = sum of n/2 iid 2cos(U), t > 0."""
    k = n / 2.0

    def kp(lam):
        x = 2 * lam
        return 2 * k * special.ive(1, x) / special.ive(0, x)

    lo, hi = 0.0, 1.0
    while kp(hi) < t:
        hi *= 2
        if hi > 1e6:
            return 0.0
    for _ in range(200):
        mid = 0.5 * (lo + hi)
        if kp(mid) < t:
            lo = mid
        else:
            hi = mid
    lam = 0.5 * (lo + hi)
    x = 2 * lam
    r = special.ive(1, x) / special.ive(0, x)
    K = k * (math.log(special.ive(0, x)) + x)
    K2 = 4 * k * (1 - r / x - r * r)
    w = math.sqrt(2 * (lam * t - K))
    v = lam * math.sqrt(K2)
    return stats.norm.sf(w) + stats.norm.pdf(w) * (1 / v - 1 / w)


def tail_inversion(n, t):
    """P(S > t) by numerical Fourier inversion (Gil-Pelaez), for validation only."""
    k = n // 2

    def f(s):
        return special.j0(2 * s) ** k * math.sin(s * t) / s

    val, _ = integrate.quad(f, 0, 40.0 / math.sqrt(n) * 6, limit=20000, epsabs=1e-15,
                            epsrel=1e-13)
    return max(0.5 - val / math.pi, 0.0)


def lowq_model(n, q):
    """E|S|^{2q} / n^q in the iid cosine model, to first order in 1/n (Edgeworth): the
    Gaussian value times (1 + kappa4 * c), kappa4 = -3/n."""
    g = 2 ** q * special.gamma(q + 0.5) / math.sqrt(math.pi)
    # E|Z|^{2q} He4(Z)/24 * kappa4, He4 = z^4 - 6 z^2 + 3
    m = lambda a: 2 ** a * special.gamma(a + 0.5) / math.sqrt(math.pi)
    corr = (m(q + 2) - 6 * m(q + 1) + 3 * m(q)) / 24.0 * (-3.0 / n)
    return g + corr


# ---------- per-prime statistics ----------

def analyse(L, n, p, J, W):
    g = primitive_root(p)
    d = (p - 1) // n
    eta = np.empty(d, dtype=np.float64)
    L.periods(p, g, n, d, eta.ctypes.data_as(ctypes.POINTER(ctypes.c_double)))
    s1 = float(eta.sum())
    e2 = eta * eta
    s2 = float(e2.sum())
    assert abs(s1 + 1) < 1e-7 * max(1.0, math.sqrt(d * n)), (p, s1)
    assert abs(s2 - (p - n)) < 1e-7 * p, (p, s2)
    a = np.abs(eta)
    imax = int(a.argmax())
    M = float(a[imax])
    out = {"p": p, "d": d, "v2": ((p - 1) & -(p - 1)).bit_length() - 1, "M": M}
    out["t"] = M / math.sqrt(n)
    # n <= 32: the support is bounded by n = sqrt(n) * sqrt(n) and the saddlepoint formula is
    # only a rough guide; use the numerical Fourier inversion there (absolute error ~1e-13).
    out["u"] = 2 * d * (tail_inversion(n, M) if n <= 32 else tail_lr(n, M))
    out["u_gauss"] = 2 * d * stats.norm.sf(M / math.sqrt(n))
    # moment ladder
    pw = e2.copy()
    for r in range(2, 6):
        pw *= e2
        sr = float(pw.sum())
        var = W[2 * r] - W[r] ** 2
        out["z%d" % r] = (sr - d * W[r]) / math.sqrt(d * var)
        # value of z_r if mu_n has NO nontrivial 2r-term relation mod p (characteristic-zero
        # regime): then sum_{b != 0} eta_b^{2r} = p W_r - n^{2r} exactly.
        out["zc%d" % r] = (W[r] - float(n) ** (2 * r)) / n / math.sqrt(d * var)
        if r == 2:
            E = (n * sr + float(n) ** 4) / p
            out["N4"] = E - (3 * n * n - 3 * n)
            out["N4pred"] = (float(n) ** 4 - 3 * n * n + 3 * n) / p
    for q in (0.25, 0.5, 0.75):
        out["low%g" % q] = float((a ** (2 * q)).mean()) / n ** q
    # tree statistics
    Jeff = 0
    while Jeff < J and d % (2 ** (Jeff + 1)) == 0:
        Jeff += 1
    out["J"] = Jeff
    sgn = 1.0 if eta[imax] > 0 else -1.0
    path, cvar = [], []
    vS2 = W[2] - W[1] ** 2
    for j in range(1, Jeff + 1):
        m = d >> j
        Pj = eta.reshape(2 ** j, m).sum(axis=0)
        path.append(float(sgn * (Pj[imax % m] - eta[imax]) / math.sqrt((2 ** j - 1) * n)))
        Vj = e2.reshape(2 ** j, m).mean(axis=0)
        cvar.append(float(Vj.var() * 2 ** j / vS2))
    out["path"] = path
    out["cvar"] = cvar
    if Jeff >= 1:
        m = d // 2
        A, B = eta[:m], eta[m:]
        P, D = A + B, A - B
        out["sib"] = float(sgn * eta[(imax + m) % d] / math.sqrt(n))
        # the same for the 32 largest |eta| (more statistical power than the single maximum)
        top = np.argpartition(a, d - 32)[d - 32:] if d > 64 else np.array([imax])
        out["sibtop"] = float((np.sign(eta[top]) * eta[(top + m) % d]).mean() / math.sqrt(n))
        # clustering of extremes: pairs among the 64 largest leaves that share the level-Jeff
        # ancestor, against the count expected for 64 uniformly placed leaves.  Extremes of a
        # branching random walk come in clusters of close relatives; independent ones do not.
        if d > 4096:
            top64 = np.argpartition(a, d - 64)[d - 64:]
            cls = np.sort(top64 % (d >> Jeff))
            _, cnts = np.unique(cls, return_counts=True)
            out["clu"] = int((cnts * (cnts - 1) // 2).sum())
            out["clu_exp"] = 2016.0 * (2 ** Jeff - 1) / (d - 1)
        out["twist"] = float(np.abs(D).max() / np.abs(P).max())
        out["sibcorr"] = float((A * B).sum() / math.sqrt((A * A).sum() * (B * B).sum()))
        # correlation of squares of siblings (fourth-order dependence)
        a2, b2 = A * A, B * B
        out["sibsqcorr"] = float(np.corrcoef(a2, b2)[0, 1])
    return out


def summarise(tag, n, rows, f):
    us = np.array([r["u"] for r in rows])
    if n <= 32:
        line = "NOTE n=%d: tail by numerical Fourier inversion (bounded support |eta| <= n = %.1f sqrt n)." % (n, math.sqrt(n))
        print(line)
        f.write(line + "\n")
    ug = np.array([r["u_gauss"] for r in rows])
    ks = stats.kstest(us, "expon")
    d_med = float(np.median([r["d"] for r in rows]))
    ld = math.log(d_med)
    brw_factor = ld  # tail inflation exp(c* x shift): (3/2 - 1/2) log log d / c*, c* = sqrt(2 log d)
    line = ("SUMMARY %s n=%d primes=%d log2(p)~%.1f log2(d)~%.1f  mean_u=%.3f median_u=%.3f "
            "KS_p(Exp1)=%.3f  [iid: mean 1, median 0.693; log-correlated: u larger by ~%.0fx]  "
            "mean_u_gaussref=%.3f" % (
                tag, n, len(rows), math.log2(rows[0]["p"]), math.log2(d_med), us.mean(),
                float(np.median(us)), ks.pvalue, brw_factor, ug.mean()))
    print(line)
    f.write(line + "\n")
    for key in ("z2", "z3", "z4", "z5"):
        z = np.array([r[key] for r in rows])
        zc = np.array([r["zc" + key[1:]] for r in rows])
        line = "   %s: mean=%.3f sd=%.3f max|z|=%.2f   [iid: 0, 1;  no-relation value: %.3g]" % (
            key, z.mean(), z.std(), np.abs(z).max(), zc.mean())
        print(line)
        f.write(line + "\n")
    n4 = np.array([r["N4"] for r in rows])
    n4p = np.array([r["N4pred"] for r in rows])
    line = "   N4 (nontrivial 4-term relations): mean=%.1f  predicted mean=%.1f  #zero=%d/%d" % (
        n4.mean(), n4p.mean(), int((np.abs(n4) < 0.5).sum()), len(rows))
    print(line)
    f.write(line + "\n")
    for q in (0.25, 0.5, 0.75):
        v = np.array([r["low%g" % q] for r in rows])
        line = "   low moment q=%g: mean=%.5f sd=%.5f  iid model=%.5f  Gaussian=%.5f" % (
            q, v.mean(), v.std(), lowq_model(n, q),
            2 ** q * special.gamma(q + 0.5) / math.sqrt(math.pi))
        print(line)
        f.write(line + "\n")
    tr = [r for r in rows if r["J"] >= 1]
    if tr:
        sib = np.array([r["sib"] for r in tr])
        tw = np.array([r["twist"] for r in tr])
        sc = np.array([r["sibcorr"] for r in tr])
        s2c = np.array([r["sibsqcorr"] for r in tr])
        st = np.array([r["sibtop"] for r in tr])
        line = "   tree: mean signed sibling of the 32 largest leaves / sqrt n: mean=%.4f sd=%.4f se=%.4f [iid 0]" % (
            st.mean(), st.std(), st.std() / math.sqrt(len(st)))
        print(line)
        f.write(line + "\n")
        cl = [r for r in tr if "clu" in r]
        if cl:
            line = ("   tree: pairs among the 64 largest leaves sharing the top probed ancestor: "
                    "total=%d over %d primes, expected for independent placement=%.2f" % (
                        sum(r["clu"] for r in cl), len(cl), sum(r["clu_exp"] for r in cl)))
            print(line)
            f.write(line + "\n")
        line = ("   tree (%d primes): sibling of max / sqrt n: mean=%.3f sd=%.3f [iid 0, 1];  "
                "max|D|/max|P|: mean=%.3f;  corr(A,B) mean=%.2e;  corr(A^2,B^2) mean=%.2e sd=%.2e"
                % (len(tr), sib.mean(), sib.std(), tw.mean(), sc.mean(), s2c.mean(), s2c.std()))
        print(line)
        f.write(line + "\n")
        Jm = min(r["J"] for r in tr)
        for j in range(Jm):
            pz = np.array([r["path"][j] for r in tr])
            cv = np.array([r["cvar"][j] for r in tr])
            line = ("   level j=%d: ancestor-of-max residual mean=%.3f sd=%.3f [iid 0, 1];  "
                    "conditional-variance ratio mean=%.3f [iid 1]" % (
                        j + 1, pz.mean(), pz.std(), cv.mean()))
            print(line)
            f.write(line + "\n")
    f.flush()


def validate_tail(f):
    line = "VALIDATION of the saddlepoint tail against Fourier inversion (P(S > t sqrt n)):"
    print(line)
    f.write(line + "\n")
    for n in (16, 64, 256):
        for t in (2.0, 3.0, 4.0, 5.0):
            a = tail_lr(n, t * math.sqrt(n))
            b = tail_inversion(n, t * math.sqrt(n))
            line = "   n=%d t=%.1f  LR=%.6e  inversion=%.6e  gauss=%.6e" % (
                n, t, a, b, stats.norm.sf(t))
            print(line)
            f.write(line + "\n")
    f.flush()


def main():
    mode = sys.argv[1] if len(sys.argv) > 1 else "quick"
    os.environ.setdefault("OMP_NUM_THREADS", "8")
    L = build_lib()
    here = os.path.dirname(os.path.abspath(__file__))
    outp = os.path.join(here, "_out_s16_l11_brw_rem_%s.txt" % mode)
    if mode == "small":
        plan = [(16, lp, 60, J) for lp in (8, 10, 12, 16, 20, 24, 28) for J in (0, 8)
                if J == 0 or lp >= 16]
        plan += [(32, lp, 60, 0) for lp in (10, 15, 20, 25, 30)]
    elif mode == "cluster":
        plan = [(64, 24, 120, 8), (256, 26, 80, 8), (1024, 28, 60, 8)]
    elif mode == "quick":
        # (n, log2 p target, number of primes, tower depth J required above n)
        plan = [(16, 12, 40, 0), (16, 20, 40, 0), (64, 18, 30, 0), (64, 18, 30, 6)]
    else:
        plan = []
        for n, lps, cnt in ((16, (8, 10, 12, 16, 20, 24, 28), 60),
                            (64, (12, 15, 18, 21, 24, 27, 30), 60),
                            (256, (16, 20, 24, 28, 32), 40),
                            (1024, (20, 24, 28, 32), 30),
                            (4096, (24, 28, 32), 24)):
            for lp in lps:
                plan.append((n, lp, cnt, 0))
                if lp - int(math.log2(n)) >= 10:
                    plan.append((n, lp, cnt, 8))
    if mode == "fermat":
        # the one prime whose coset tree is binary all the way to the root: p = 2^16 + 1
        with open(outp, "w") as f:
            for n in (16, 64, 256, 1024, 4096):
                W = wick_counts(n, 10)
                r = analyse(L, n, 65537, 16, W)
                line = "FERMAT p=65537 n=%d d=%d J=%d M/sqrt(n)=%.4f u=%.4f z2=%.3f z3=%.3f N4=%.1f sib=%.3f path=%s" % (
                    n, r["d"], r["J"], r["t"], r["u"], r["z2"], r["z3"], r["N4"], r.get("sib", float("nan")),
                    " ".join("%.2f" % x for x in r["path"]))
                print(line)
                f.write(line + "\n")
        return
    if mode == "recheck":
        # independent sample for the one cell of the full run with a small KS p-value
        # (n=64, tower, p ~ 2^30: KS p = 0.003 among 35 cells): primes 61..180 of the same
        # progression.
        with open(outp, "w") as f:
            n, lp, J = 64, 30, 8
            W = wick_counts(n, 10)
            ps = primes_in_progression(2 ** lp, n * 2 ** J, 180)[60:]
            rows = [analyse(L, n, p, 8, W) for p in ps]
            summarise("tower(J>=8), primes 61..180", n, rows, f)
        return
    with open(outp, "w") as f:
        validate_tail(f)
        for n, lp, cnt, J in plan:
            W = wick_counts(n, 10)
            ps = primes_in_progression(2 ** lp, n * 2 ** J, cnt)
            rows = []
            for p in ps:
                r = analyse(L, n, p, max(J, 8), W)
                rows.append(r)
                f.write("ROW n=%d %s\n" % (n, " ".join(
                    "%s=%s" % (k, ("%.6g" % v if isinstance(v, float) else v))
                    for k, v in r.items() if k not in ("path", "cvar"))))
            summarise("generic" if J == 0 else "tower(J>=%d)" % J, n, rows, f)
    print("wrote", outp)


if __name__ == "__main__":
    main()
