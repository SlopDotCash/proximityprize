#!/usr/bin/env python3
"""s16_l08_dc_fluctuation.py -- the DC-subtracted energy of mu_n as a sum over the ideal lattice:
mean, variance, and how often `DCEnergyBound` (constant exactly one) fails (lane 08).

Notation.  n = 2^m, p == 1 (mod n), G = mu_n < F_p^x, eta_b = sum_{x in G} e_p(bx) (real).
    E_r(p)   = #{(x,y) in G^r x G^r : sum x = sum y}                 (`rEnergy G r`)
    E0_r     = characteristic-zero energy = #{closed 2r-step walks in Z^(n/2)}
    Wick_r   = (2r-1)!! n^r
    D_r(p)   = p E_r(p) - n^(2r) = sum_{b != 0} eta_b^(2r)           (DC-subtracted)
    `DCEnergyBound G r`   <=>   D_r(p) <= p Wick_r.

Lattice form (exact, see s16_l08_deep_energy.py):  E_r(p) = sum_{v in Lambda_p} W_2r(v), where
Lambda_p is the prime ideal above p inside Z[zeta_n] = Z^(n/2) and W_N(v) counts N-step walks 0 -> v.

Model.  If every nonzero v outside the trivial classes lies in Lambda_p "with probability 1/p,
independently up to the rotation orbit {+-zeta^i v} (size n)", then
    mean  D_r(p)  =  (p-1) E0_r,
    var   D_r(p)  =  p n (E0_{2r} - E0_r^2)          (uses sum_v W_2r(v)^2 = W_4r(0) = E0_{2r}),
the same two numbers one gets from (p-1)/n independent samples of the torus variable
F = sum_{i <= n/2} 2 cos(theta_i).  The Wick threshold sits above the mean by only
    p (Wick_r - E0_r)  ~  p Wick_r * r(r-1)/(2n),
so the standardized margin is
    t_r(n,p) = (p Wick_r - (p-1) E0_r) / sqrt(p n (E0_{2r} - E0_r^2)).
The Gaussian reading "fails for a proportion 1 - Phi(t_r) of primes" needs the variance of the sum
of N = (p-1)/n copies of F^(2r) to be carried by many cosets, N * P(Z^2 > 4r) >> 1, i.e.
r < (ln N)/2.  That is stronger than a small relative standard deviation (r < (ln N)/ln 4).
Between the two the variance sits in rare cosets, the median of the sum is below its mean, and
the violation probability is below 1/2; it has to be simulated (`--montecarlo`, and the `predMC`
column of `--census`).  A second validity condition is `Keff >> 1` (many lattice orbits).

Part A (`--census`) tests the model against EXACT energies for every prime p == 1 (mod n) in a
range: empirical mean and variance of z = (D_r - (p-1)E0_r)/sd, and the observed violation
frequency against the Gaussian value and against a direct simulation of the i.i.d. torus model.
Model 1 removes the l1-norm-2 vectors, which are never in the lattice.  Exact integers throughout
(int64 class-transfer convolution with overflow guard, Python integers for the sums of squares).

Part B (`--production`) evaluates the same margins, exactly from the characteristic-zero energies,
at the production shape n = 2^30 and the two named primes, and `--montecarlo` simulates the
i.i.d. model there (exact Poisson process of the largest coset values, Gaussian bulk with the
exact truncated covariance).  These are MODEL predictions, not measurements.

Part C (`--tower`) measures the exact doubling constants kappa = D_r(2n)/(2^r D_r(n)) along
mu_n < mu_2n at fixed p and the correlation of the deviations at consecutive levels.

Usage:
    python3 s16_l08_dc_fluctuation.py --census --n 64 --lo 100000 --hi 400000 --R 8 --jobs 8 --mctrials 2000
    python3 s16_l08_dc_fluctuation.py --production
    python3 s16_l08_dc_fluctuation.py --montecarlo --trials 20000
    python3 s16_l08_dc_fluctuation.py --tower --n 256 --levels 2 --lo 300000 --hi 4000000 --R 6
Needs numpy for --census.
"""
import argparse
import math
import sys
from fractions import Fraction
from multiprocessing import Pool

P1 = 365375409332725729550921208179070755120141565953   # 2^30 (2^128 + 263) + 1
P2 = 730750818665451459101842416358141509841924915201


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


def dfact(r):
    out = 1
    for k in range(1, 2 * r, 2):
        out *= k
    return out


def char0_energies(n, R):
    """E0_r for r = 0..R: closed 2r-step walks in Z^(n/2).
    (2r)! [u^r] S(u)^d,  S(u) = sum_m u^m/(m!)^2,  d = n/2  (u = t^2)."""
    d = n // 2
    s = [Fraction(1, math.factorial(m) ** 2) for m in range(R + 1)]
    pw = [Fraction(0)] * (R + 1)
    pw[0] = Fraction(1)
    for k in range(1, R + 1):
        acc = Fraction(0)
        for j in range(1, k + 1):
            acc += (d * j - (k - j)) * s[j] * pw[k - j]
        pw[k] = acc / k
    out = []
    for r in range(R + 1):
        v = pw[r] * math.factorial(2 * r)
        assert v.denominator == 1
        out.append(v.numerator)
    return out


def _pow_series(s, e, R):
    """Coefficients 0..R of (sum_k s[k] u^k)^e, s[0] = 1, e a nonnegative integer."""
    pw = [Fraction(0)] * (R + 1)
    pw[0] = Fraction(1)
    for k in range(1, R + 1):
        acc = Fraction(0)
        for j in range(1, k + 1):
            acc += (e * j - (k - j)) * s[j] * pw[k - j]
        pw[k] = acc / k
    return pw


def _mul(a, b, R):
    c = [Fraction(0)] * (R + 1)
    for i, x in enumerate(a):
        if x:
            for j, y in enumerate(b):
                if i + j > R:
                    break
                c[i + j] += x * y
    return c


def norm2_masses(n, R):
    """A_r = sum over the l1-norm-2 vectors v of Z^(n/2) of W_2r(v), and B_r = sum of W_2r(v)^2.
    These vectors (+-e_i +-e_j, i != j, and +-2 e_i) are never in the ideal lattice of an odd
    prime p == 1 (mod n): they are differences/sums of two distinct n-th roots of unity or 2 zeta^i.
    With u = t^2:  W_2r(1,1) = (2r)! [u^(r-1)] T1(u)^2 S(u)^(d-2),  W_2r(2) = (2r)! [u^(r-1)] T2(u) S(u)^(d-1)."""
    d = n // 2
    S = [Fraction(1, math.factorial(m) ** 2) for m in range(R + 1)]
    T1 = [Fraction(1, math.factorial(m) * math.factorial(m + 1)) for m in range(R + 1)]
    T2 = [Fraction(1, math.factorial(m) * math.factorial(m + 2)) for m in range(R + 1)]
    w11 = _mul(_mul(T1, T1, R), _pow_series(S, d - 2, R), R)
    w2 = _mul(T2, _pow_series(S, d - 1, R), R)
    A, B = [0], [0]
    for r in range(1, R + 1):
        a11 = w11[r - 1] * math.factorial(2 * r)
        a2 = w2[r - 1] * math.factorial(2 * r)
        assert a11.denominator == 1 and a2.denominator == 1
        a11, a2 = a11.numerator, a2.numerator
        c11, c2 = 2 * d * (d - 1), 2 * d
        A.append(c11 * a11 + c2 * a2)
        B.append(c11 * a11 * a11 + c2 * a2 * a2)
    return A, B


def phi_upper(t):
    return 0.5 * math.erfc(t / math.sqrt(2.0))


def isqrt_float(x):
    """sqrt of a (possibly huge) positive Fraction/int as float mantissa-safe."""
    if isinstance(x, Fraction):
        num, den = x.numerator, x.denominator
    else:
        num, den = x, 1
    return math.exp(0.5 * (math.log(num) - math.log(den))) if num > 0 else 0.0


def big_log(x):
    return math.log(x) if not isinstance(x, Fraction) else math.log(x.numerator) - math.log(x.denominator)


# ----------------------------------------------------------------------------- exact energies


def energies_exact(n, p, R):
    """Exact E_r(mu_n; F_p), r = 0..R, by the class-transfer convolution (mu_n-invariant
    representation function stored on the (p-1)/n cosets plus the zero class)."""
    import numpy as np
    assert n ** R < 2 ** 62, "int64 overflow guard"
    m = (p - 1) // n
    # primitive root
    fac = []
    t, q = p - 1, 2
    while q * q <= t:
        if t % q == 0:
            fac.append(q)
            while t % q == 0:
                t //= q
        q += 1
    if t > 1:
        fac.append(t)
    gam = 2
    while any(pow(gam, (p - 1) // f, p) == 1 for f in fac):
        gam += 1
    pw = np.ones(1, dtype=np.int64)
    while len(pw) < p - 1:
        step = pow(gam, len(pw), p)
        pw = np.concatenate([pw, pw * step % p])
    pw = pw[: p - 1]
    log = np.zeros(p, dtype=np.int64)
    log[pw] = np.arange(p - 1, dtype=np.int64)
    G = pw[np.arange(n) * m]                          # mu_n
    reps = pw[:m]                                     # coset representatives gam^j
    c = (reps[:, None] - G[None, :]) % p              # (m, n)
    T = np.where(c == 0, m, log[c] % m)               # class index, m = zero class
    rep = np.zeros(m + 1, dtype=np.int64)
    rep[m] = 1                                        # r = 0: delta at 0
    E = [1]
    for _ in range(R):
        new = np.empty(m + 1, dtype=np.int64)
        new[:m] = rep[T].sum(axis=1)
        new[m] = n * rep[0]                           # 0 - x in G = class of -1 = class 0
        rep = new
        lst = rep.tolist()
        E.append(lst[m] * lst[m] + n * sum(x * x for x in lst[:m]))
    return E


def _mc_cell_job(args):
    """Violation counts of the i.i.d. torus model at a census cell: N = (p-1)/n independent samples
    of F = sum_{i <= n/2} 2 cos(theta_i), model D_r = n * sum F^(2r), violation iff D_r > p Wick_r."""
    import numpy as np
    n, p, R, trials, seed = args
    rng = np.random.default_rng(seed)
    N, d = (p - 1) // n, n // 2
    thr = [float(Fraction(p * dfact(r) * n ** r, n)) for r in range(R + 1)]
    cnt = [0] * (R + 1)
    for _ in range(trials):
        F = np.zeros(N)
        for c0 in range(0, d, 64):
            c = min(64, d - c0)
            F += 2 * np.cos(2 * np.pi * rng.random((N, c))).sum(axis=1)
        F2 = F * F
        pw = np.ones(N)
        for r in range(1, R + 1):
            pw *= F2
            if pw.sum() > thr[r]:
                cnt[r] += 1
    return cnt


def mc_cell(n, plist, R, trials, jobs, seed):
    """Mixture over the primes in plist (equal weights)."""
    per = max(1, trials // len(plist))
    with Pool(jobs) as pool:
        res = pool.map(_mc_cell_job, [(n, p, R, per, seed + i) for i, p in enumerate(plist)], chunksize=1)
    tot = per * len(plist)
    return [sum(c[r] for c in res) / tot for r in range(R + 1)], tot


def _census_job(args):
    n, p, R = args
    return p, energies_exact(n, p, R)


def census(n, lo, hi, R, jobs, maxprimes, mctrials=0):
    primes = []
    q = lo - (lo % n) + 1
    if q < lo:
        q += n
    while q <= hi:
        if is_prime(q):
            primes.append(q)
        q += n
    if maxprimes and len(primes) > maxprimes:
        stride = len(primes) / maxprimes
        primes = [primes[int(i * stride)] for i in range(maxprimes)]
    E0 = char0_energies(n, 2 * R)
    print("# census n=%d primes p==1 mod n in [%d,%d]: %d primes, depths 1..%d" % (n, lo, hi, len(primes), R))
    print("# selfcheck: E_r(p) >= E0_r for all, and E_1 = n")
    with Pool(jobs) as pool:
        data = pool.map(_census_job, [(n, p, R) for p in primes], chunksize=4)
    for p, E in data:
        assert E[1] == n and all(E[r] >= E0[r] for r in range(R + 1)), (p, E)
    A, B = norm2_masses(n, R)
    print("# model 0: mean (p-1)E0_r, var p n (E0_2r - E0_r^2).  model 1 (refined): the l1-norm-2 vectors are")
    print("#   never in the ideal lattice, so mean (p-1)E0_r - A_r, var p n (E0_2r - E0_r^2 - B_r).")
    if mctrials:
        ps = sorted(pp for pp, _ in data)
        nq = min(24, len(ps))
        plist = [ps[(2 * i + 1) * len(ps) // (2 * nq)] for i in range(nq)]
        mcp, mctot = mc_cell(n, plist, R, mctrials, jobs, 20261216)
        print("# predMC: violation frequency of the i.i.d. torus model (N=(p-1)/n independent samples of"
              " sum 2cos), averaged over %d census primes at evenly spaced quantiles, %d trials in all; the"
              " model has no second-moment constraint, so compare where varfrac is near 1" % (nq, mctot))
    else:
        mcp = None
    print("# r | slack=1-E0/Wick | median Keff | model0: mean z, var z | model1: mean z, var z, varfrac |"
          " viol observed | predicted Gauss model0, model1 | predMC | max m_r | first violator")
    for r in range(1, R + 1):
        wick = dfact(r) * n ** r
        varc0 = E0[2 * r] - E0[r] ** 2
        varc1 = varc0 - B[r]
        z0, z1, viol, pred0, pred1, keffs = [], [], 0, 0.0, 0.0, []
        worst, ex = None, None
        for p, E in data:
            D = p * E[r] - n ** (2 * r)
            sd0 = isqrt_float(p * n * varc0)
            z0.append((D - (p - 1) * E0[r]) / sd0)
            pred0 += phi_upper((p * wick - (p - 1) * E0[r]) / sd0)
            if varc1 > 0:
                sd1 = isqrt_float(p * n * varc1)
                z1.append((D - (p - 1) * E0[r] + A[r]) / sd1)
                pred1 += phi_upper((p * wick - (p - 1) * E0[r] + A[r]) / sd1)
            keffs.append(math.exp(4 * r * math.log(n) - math.log(p) - math.log(n) - math.log(E0[2 * r])))
            mr = D / (p * wick)
            if worst is None or mr > worst:
                worst = mr
            if D > p * wick:
                viol += 1
                if ex is None:
                    ex = p
        k = len(z0)

        def mv(zs):
            if not zs:
                return float("nan"), float("nan")
            m = sum(zs) / len(zs)
            return m, sum((z - m) ** 2 for z in zs) / max(1, len(zs) - 1)
        m0, v0 = mv(z0)
        m1, v1 = mv(z1)
        keffs.sort()
        print("r=%2d slack=%.5f Keff=%.3g | m0: mean=%+.3f var=%.3f | m1: mean=%+.3f var=%.3f varfrac=%.4f |"
              " viol=%d/%d=%.4f pred0=%.4f pred1=%.4f | predMC=%s | max_m_r=%.4f ex=%s"
              % (r, 1 - E0[r] / wick, keffs[k // 2], m0, v0, m1, v1,
                 (varc1 / varc0) if varc0 else float("nan"), viol, k, viol / k, pred0 / k,
                 (pred1 / k) if z1 else float("nan"),
                 ("%.4f" % mcp[r]) if mcp else "n/a", worst, ex))


# ----------------------------------------------------------------------------- production table


def production(rmax):
    n = 2 ** 30
    E0 = char0_energies(n, 2 * rmax)
    for name, p in (("p1", P1), ("p2", P2)):
        assert is_prime(p) and (p - 1) % n == 0
        N = (p - 1) // n
        lnN = math.log(N)
        print("# production shape n=2^30, %s=%d (log2 p = %.2f), cosets N=(p-1)/n, ln N = %.2f" % (
            name, p, math.log2(p), lnN))
        print("# r | slack=1-E0_r/Wick_r | rel sd of D_r (model) | t_r | P_Gauss(viol) [valid when relsd<<1] |"
              " single-coset bound: x_r^2=(N (2r-1)!!)^(1/r), N*P(Z^2>x_r^2)")
        for r in list(range(1, 41, 3)) + list(range(41, min(rmax, 130) + 1, 2)) + list(range(135, rmax + 1, 10)):
            wick = dfact(r) * n ** r
            slack = 1 - Fraction(E0[r], wick)
            varc = E0[2 * r] - E0[r] ** 2
            ln_relsd = 0.5 * (math.log(p) + math.log(n) + big_log(varc)) - math.log(p) - math.log(wick)
            relsd = math.exp(ln_relsd) if ln_relsd < 700 else float("inf")
            t = float(slack) / relsd if relsd > 0 else float("inf")
            pg = phi_upper(t)
            x2 = math.exp((lnN + math.log(dfact(r))) / r)
            # N * P(Z^2 > x2), Z standard normal, via log to avoid underflow
            lg = lnN - x2 / 2 - math.log(math.sqrt(x2 * math.pi / 2))
            psingle = math.exp(lg) if lg < 0 else 1.0
            ln_keff = 4 * r * math.log(n) - math.log(p) - math.log(n) - math.log(E0[2 * r])
            # expected number of cosets that carry the variance of sum Z^(4r): N * P(Z^2 > 4r)
            ln_car = math.log((p - 1) // n) + float(log_surv(4.0 * r)) if 4 * r > 60 else 99.0
            if ln_keff < 0:
                regime = "no-wrap (fewer than one lattice orbit expected; model n/a, bound holds via slack)"
            elif t > 3:
                regime = "slack-dominated"
            elif ln_car > math.log(100):
                regime = "Gaussian coin-flip"
            elif relsd < 0.3:
                regime = "variance carried by rare cosets (PGauss overestimates; see --montecarlo)"
            else:
                regime = "heavy-tail (PGauss n/a; see --montecarlo)"
            print("r=%3d slack=%.3e relsd=%.3e t=%.3e PGauss=%.4f x2=%.2f Psingle=%.3e log10Keff=%.1f"
                  " log10carriers=%.1f  %s" % (
                      r, float(slack), relsd, t, pg, x2, psingle, ln_keff / math.log(10),
                      ln_car / math.log(10), regime))
        print()


# ----------------------------------------------------------------------------- i.i.d. model, all depths


def log_surv(x):
    """log P(Z^2 > x) for standard normal Z, x large (asymptotic series, rel. error < 1e-7 for x > 60)."""
    import numpy as np
    y2 = x / 2.0
    ser = 1 - 1 / (2 * y2) + 3 / (4 * y2 ** 2) - 15 / (8 * y2 ** 3) + 105 / (16 * y2 ** 4)
    return -y2 - 0.5 * np.log(y2 * math.pi) + np.log(ser)


def reg_lower_gamma(a, x):
    """Regularized lower incomplete gamma P(a, x) by the power series (a, x > 0)."""
    term = 1.0 / a
    tot = term
    k = 1
    while True:
        term *= x / (a + k)
        tot += term
        if term < tot * 1e-17:
            break
        k += 1
    return math.exp(a * math.log(x) - x - math.lgamma(a)) * tot


def montecarlo(p, trials, lam, rlo, rhi, seed):
    """Violation probabilities of `DCEnergyBound G r` at n = 2^30 in the model
    'the N = (p-1)/n coset values eta/sqrt(n) are i.i.d. with the law of the torus variable':
    exceedances above a high level are simulated exactly as a Poisson process with the Gaussian
    tail, the bulk by its mean (times the exact characteristic-zero factor E0_r/Wick_r) and a
    jointly Gaussian fluctuation with the exact truncated covariance."""
    import numpy as np
    n = 2 ** 30
    N = (p - 1) // n
    lnN = math.log(N)
    rs = list(range(rlo, rhi + 1))
    E0 = char0_energies(n, rhi)
    slack = [float(1 - Fraction(E0[r], dfact(r) * n ** r)) for r in rs]
    ldf = {k: math.log(dfact(k)) for k in range(1, 2 * rhi + 1)}
    # level u2 with N * P(Z^2 > u2) = lam
    lo, hi = 60.0, 400.0
    for _ in range(200):
        mid = 0.5 * (lo + hi)
        if lnN + float(log_surv(np.float64(mid))) > math.log(lam):
            lo = mid
        else:
            hi = mid
    u2 = 0.5 * (lo + hi)
    ls_u = float(log_surv(np.float64(u2)))
    # bulk: truncated moments E[Z^(2k); Z^2 <= u2] = (2k-1)!! * P(chi2_{2k+1} <= u2)
    trunc = {k: reg_lower_gamma(k + 0.5, u2 / 2) for k in range(1, 2 * rhi + 1)}
    mean = np.array([trunc[r] * (1 - sl) for r, sl in zip(rs, slack)])     # units of N (2r-1)!!
    R = len(rs)
    cov = np.empty((R, R))
    for i, r in enumerate(rs):
        for j, r2 in enumerate(rs):
            lg = ldf[r + r2] - ldf[r] - ldf[r2] - lnN
            c = math.exp(lg) * trunc[r + r2] if lg < 700 else float("inf")
            cov[i, j] = c - trunc[r] * trunc[r2] / N
    sd = np.sqrt(np.clip(np.diag(cov), 0, None))
    corr = cov / np.outer(sd, sd)
    w, V = np.linalg.eigh(corr)
    L = V * np.sqrt(np.clip(w, 0, None))
    rng = np.random.default_rng(seed)
    rarr = np.array(rs, dtype=np.float64)
    cst = np.array([lnN + ldf[r] for r in rs])
    viol = np.zeros(R)
    anyv = 0
    kmax = []
    any_shallow = 0   # some r <= 62
    for _ in range(trials):
        K = rng.poisson(lam)
        tgt = ls_u + np.log(rng.random(K))
        x = u2 - 2 * (tgt - ls_u)
        for _ in range(8):
            x = x - (log_surv(x) - tgt) / (-0.5 - 0.5 / x)
        lx = np.log(x)
        top = np.exp(np.outer(rarr, lx) - cst[:, None]).sum(axis=1)
        noise = sd * (L @ rng.standard_normal(R))
        ratio = top + mean + noise          # model D_r / (p Wick_r), up to the factor (p-1)/p
        v = ratio > 1.0
        viol += v
        anyv += bool(v.any())
        kmax.append(float(np.exp((np.log(np.maximum(ratio, 1e-300)) / rarr).max())))
    print("# i.i.d. model, n=2^30, log2 p=%.2f, ln N=%.2f; level u^2=%.3f with %d expected exceedances; %d trials, seed %d"
          % (math.log2(p), lnN, u2, lam, trials, seed))
    print("# r : model P(DCEnergyBound G r fails)")
    for i, r in enumerate(rs):
        print("r=%3d  P_fail=%.4f" % (r, viol[i] / trials))
    print("# model P(some depth in [%d,%d] fails) = %.4f" % (rlo, rhi, anyv / trials))
    kmax.sort()
    qs = [0.5, 0.9, 0.99, 0.999]
    print("# K* = max over these depths of (D_r/(p Wick_r))^(1/r), the least constant for which"
          " `DCEnergyBoundWithConstant G r K` holds at all of them:")
    print("#   quantiles " + ", ".join("%g%%: %.4f" % (100 * q, kmax[min(trials - 1, int(q * trials))]) for q in qs)
          + ", max: %.4f" % kmax[-1])
    for K in (1.02, 1.05, 1.1):
        print("#   model P(K* > %.2f) = %.5f" % (K, sum(1 for x in kmax if x > K) / trials))


# ----------------------------------------------------------------------------- 2-adic tower


def _tower_job(args):
    N, levels, p, R = args
    return p, [energies_exact(N >> j, p, R) for j in range(levels, -1, -1)]


def tower(N, levels, lo, hi, R, jobs, maxprimes):
    """Sibling-coset doubling mu_n -> mu_2n = mu_n u zeta mu_n at a fixed prime p == 1 (mod N).
    D_r(2n) = sum_b (eta_b + eta_{zeta b})^(2r) = kappa * 2^r * D_r(n); an l^2-decoupling or
    congruencing induction along the tower needs kappa <= 1 + (summable error).  Reports the
    exact kappa over a census of primes and the correlation between the standardized deviations
    of consecutive levels, against the model value (the pure terms eta_b^(2r) + eta_{zeta b}^(2r)
    carry only a 2^(1-r) share of the level-2n energy)."""
    primes = []
    q = lo - (lo % N) + 1
    if q < lo:
        q += N
    while q <= hi:
        if is_prime(q):
            primes.append(q)
        q += N
    if maxprimes and len(primes) > maxprimes:
        stride = len(primes) / maxprimes
        primes = [primes[int(i * stride)] for i in range(maxprimes)]
    ns = [N >> j for j in range(levels, -1, -1)]
    with Pool(jobs) as pool:
        data = pool.map(_tower_job, [(N, levels, p, R) for p in primes], chunksize=2)
    E0 = {n: char0_energies(n, 2 * R) for n in ns}
    print("# tower census: primes p==1 mod %d in [%d,%d]: %d primes; levels %s; depths 2..%d"
          % (N, lo, hi, len(primes), ns, R))
    print("# n->2n r | kappa0 (char 0) | kappa: min, median, max | share of pure terms 2^(1-r)/kappa_med |"
          " corr(z_n, z_2n): Pearson, rank (Spearman), model | var-explained (model corr^2)")
    for li in range(len(ns) - 1):
        n, n2 = ns[li], ns[li + 1]
        for r in range(2, R + 1):
            k0 = Fraction(E0[n2][r], 2 ** r * E0[n][r])
            kap, za, zb = [], [], []
            for p, Es in data:
                Da = p * Es[li][r] - n ** (2 * r)
                Db = p * Es[li + 1][r] - n2 ** (2 * r)
                kap.append(Db / (2 ** r * Da))
                za.append((Da - (p - 1) * E0[n][r]) / isqrt_float(p * n * (E0[n][2 * r] - E0[n][r] ** 2)))
                zb.append((Db - (p - 1) * E0[n2][r]) / isqrt_float(p * n2 * (E0[n2][2 * r] - E0[n2][r] ** 2)))
            kap.sort()
            k = len(kap)
            def ranks(zs):
                order = sorted(range(len(zs)), key=lambda i: zs[i])
                rk = [0] * len(zs)
                for pos, i in enumerate(order):
                    rk[i] = pos
                return rk

            def pearson(xs, ys):
                ma, mb = sum(xs) / k, sum(ys) / k
                cov = sum((x - ma) * (y - mb) for x, y in zip(xs, ys))
                va = sum((x - ma) ** 2 for x in xs)
                vb = sum((y - mb) ** 2 for y in ys)
                return cov / math.sqrt(va * vb)
            corr = pearson(za, zb)
            rho = pearson(ranks(za), ranks(zb))
            # model: F, F' i.i.d. with moments E0[n]; level 2n variable F + F'.
            m = E0[n]
            c = 0
            for j in range(0, r + 1):
                c += math.comb(2 * r, 2 * j) * (m[r + j] - m[r] * m[j]) * m[r - j]
            var_n = m[2 * r] - m[r] ** 2
            var_2n = E0[n2][2 * r] - E0[n2][r] ** 2
            cm = float(Fraction(2 * c * c, var_n * var_2n)) ** 0.5
            print("%4d->%4d r=%d | k0=%.5f | kappa min=%.4f med=%.4f max=%.4f | pure=%.4f |"
                  " corr obs=%+.3f rank=%+.3f model=%.3f | %.4f"
                  % (n, n2, r, float(k0), kap[0], kap[k // 2], kap[-1], 2 ** (1 - r) / kap[k // 2],
                     corr, rho, cm, cm * cm))


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--census", action="store_true")
    ap.add_argument("--production", action="store_true")
    ap.add_argument("--n", type=int, default=64)
    ap.add_argument("--lo", type=int, default=100000)
    ap.add_argument("--hi", type=int, default=200000)
    ap.add_argument("--R", type=int, default=8)
    ap.add_argument("--jobs", type=int, default=4)
    ap.add_argument("--maxprimes", type=int, default=0)
    ap.add_argument("--rmax", type=int, default=160)
    ap.add_argument("--montecarlo", action="store_true")
    ap.add_argument("--mctrials", type=int, default=0)
    ap.add_argument("--tower", action="store_true")
    ap.add_argument("--levels", type=int, default=2)
    ap.add_argument("--trials", type=int, default=20000)
    ap.add_argument("--seed", type=int, default=20261216)
    a = ap.parse_args()
    if a.census:
        census(a.n, a.lo, a.hi, a.R, a.jobs, a.maxprimes, a.mctrials)
    if a.production:
        production(a.rmax)
    if a.tower:
        tower(a.n, a.levels, a.lo, a.hi, a.R, a.jobs, a.maxprimes)
    if a.montecarlo:
        for pp in (P1, P2):
            montecarlo(pp, a.trials, 4000, 38, 160, a.seed)
    if not (a.census or a.production or a.montecarlo or a.tower):
        ap.print_help()
        sys.exit(2)


if __name__ == "__main__":
    main()
