#!/usr/bin/env python3
"""s16_l08_periods.py -- Gauss periods of mu_n < F_p^x computed directly, for fields too large
for the integer energy census: violation rate of the constant-one DC energy bound as a function
of theta = log n / log p, and the largest periods against the i.i.d. model (lane 08).

For n = 2^m, a prime p == 1 (mod n) with p < 2^31, and N = (p-1)/n cosets c mu_n:
    eta_c = sum_{x in mu_n} cos(2 pi c x / p)                    (real, since -1 in mu_n)
    y_c   = eta_c^2 / n
    D_r   = sum_{b != 0} eta_b^(2r) = n^(r+1) sum_c y_c^r
    m_r   = D_r / (p (2r-1)!! n^r) = (n/p) sum_c y_c^r / (2r-1)!!
`DCEnergyBound mu_n r`  <=>  m_r <= 1.   K* = max_{2 <= r <= R} m_r^(1/r) is the least constant
for which `DCEnergyBoundWithConstant mu_n r K` holds at all those depths.

This is FLOATING POINT (float64 cosines, about 1e-12 relative error on the sums), not integer
arithmetic.  Controls: the identity n sum_c y_c = p - n is asserted to 1e-9; `--validate` compares
m_r with the exact integer energies of s16_l08_dc_fluctuation.py; every cell reports
min |m_r - 1| over its primes and depths, which is the margin by which any verdict could depend
on rounding.

The CENTRED lines compare D_r with its model mean (p-1) E0_r (E0_r the characteristic-zero energy)
instead of the Wick budget.  At small n the Wick budget sits far above that mean (by the factor
Wick_r/E0_r), which is why violations become rare as p grows at fixed n; at n = 2^30 the two
thresholds agree to 1e-6, so the centred rate is the small-n proxy for the production question.

The model column replaces the N periods by N independent samples of sum_{i <= n/2} 2 cos(theta_i)
and runs them through the same code (one model draw per prime, seeded by p).

Usage:
    python3 s16_l08_periods.py --validate
    python3 s16_l08_periods.py --cell 64:31:60 --cell 64:27:200 --R 30 --jobs 6
        (cell = n:bits:count, `count` pseudo-randomly placed primes p == 1 (mod n) in [2^(bits-1), 2^bits))
Needs numpy.
"""
import argparse
import math
from multiprocessing import Pool

# numpy and the exact-energy helper are imported in main(), after the
# arguments are validated: an out-of-domain run must refuse cleanly
# (and --help must work) on a machine without numpy, instead of dying
# on the import before argparse ever sees the bad value.
np = None
char0_energies = None

CH = 1 << 15
DEPTHS = (2, 3, 4, 5, 6, 8, 10, 12, 14, 16, 20, 24, 30)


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


def prime_factors(m):
    out, d = [], 2
    while d * d <= m:
        if m % d == 0:
            out.append(d)
            while m % d == 0:
                m //= d
        d += 1
    if m > 1:
        out.append(m)
    return out


def primitive_root(p):
    fs = prime_factors(p - 1)
    for h in range(2, p):
        if all(pow(h, (p - 1) // f, p) != 1 for f in fs):
            return h
    raise ValueError


def dfact(r):
    out = 1
    for k in range(1, 2 * r, 2):
        out *= k
    return out


def periods(n, p):
    """The N = (p-1)/n coset periods eta_c, c = h^j, j < N."""
    N = (p - 1) // n
    h = primitive_root(p)
    g = pow(h, N, p)
    xs = np.empty(n // 2, dtype=np.int64)
    x = 1
    for i in range(n // 2):
        xs[i] = x
        x = x * g % p
    c = np.empty(N, dtype=np.int64)
    c[0] = 1
    filled = 1
    while filled < N:
        m = min(filled, N - filled)
        c[filled:filled + m] = c[:m] * pow(h, filled, p) % p
        filled += m
    eta = np.empty(N)
    w = 2 * math.pi / p
    for a in range(0, N, CH):
        cc = c[a:a + CH]
        acc = np.zeros(len(cc))
        for xi in xs:
            acc += np.cos((cc * xi % p) * w)
        eta[a:a + CH] = 2 * acc
    return eta


def model_periods(n, p):
    N = (p - 1) // n
    rng = np.random.default_rng(p)
    eta = np.empty(N)
    w = 2 * math.pi
    for a in range(0, N, CH):
        k = min(CH, N - a)
        acc = np.zeros(k)
        for _ in range(n // 2):
            acc += np.cos(rng.random(k) * w)
        eta[a:a + k] = 2 * acc
    return eta


def stats(eta, n, p, R, check):
    y = eta * eta / n
    if check:
        s1 = float(np.sum(y)) * n
        assert abs(s1 - (p - n)) < 1e-9 * p, (n, p, s1, p - n)
    top = np.sort(np.partition(y, len(y) - 3)[-3:])[::-1]
    m = [0.0] * (R + 1)
    pw = np.ones(len(y))
    for r in range(1, R + 1):
        pw *= y
        m[r] = n * float(np.sum(pw)) / (p * dfact(r))
    return {"top": [float(t) for t in top], "m": m}


def _job(args):
    # A spawn-context worker re-imports this module without main()
    # having run, so np is still the placeholder there.
    global np
    if np is None:
        import numpy as np
    n, p, R, with_model = args
    obs = stats(periods(n, p), n, p, R, True)
    mod = stats(model_periods(n, p), n, p, R, False) if with_model else None
    return p, obs, mod


def primes_after(n, bits, count):
    """`count` primes p == 1 (mod n), each the first one after a pseudo-random start in
    [2^(bits-1), 2^bits).  (Primes just above a power of two are NOT used: for them 2 satisfies
    a short relation and the periods are visibly structured.)"""
    rng = np.random.default_rng(1000 * n + bits)
    out = set()
    lo, hi = 1 << (bits - 1), 1 << bits
    tries = 0
    while len(out) < count and tries < 50 * count:
        tries += 1
        s = int(rng.integers(lo, hi))
        q = s - (s % n) + 1
        while q < hi and not is_prime(q):
            q += n
        if q < hi:
            out.add(q)
    return sorted(out)


def summarize(tag, rows, R, n=None, ps=None, E0=None):
    k = len(rows)
    if E0 is not None:
        # centred test: D_r against its model mean (p-1) E0_r instead of the Wick budget p Wick_r.
        # c_r = m_r * p Wick_r / ((p-1) E0_r); at n = 2^30 the two thresholds differ by 1e-6.
        ratio = [float(dfact(r) * n ** r) / float(E0[r]) for r in range(R + 1)]
        cen = [[s["m"][r] * ratio[r] * p / (p - 1.0) for r in range(R + 1)] for s, p in zip(rows, ps)]
        anyc = sum(1 for c in cen if any(c[r] > 1 for r in range(4, R + 1)))
        perc = " ".join("%d:%d" % (r, sum(1 for c in cen if c[r] > 1)) for r in DEPTHS if r <= R)
        print("  %-5s CENTRED (D_r > (p-1) E0_r): some depth 4..%d: %d/%d = %.3f | per depth  %s"
              % (tag, R, anyc, k, anyc / k, perc))
    anyv = sum(1 for s in rows if any(s["m"][r] > 1 for r in range(2, R + 1)))
    kst = sorted(max(s["m"][r] ** (1.0 / r) for r in range(2, R + 1)) for s in rows)
    tops = sorted(s["top"][0] for s in rows)
    per = " ".join("%d:%d" % (r, sum(1 for s in rows if s["m"][r] > 1)) for r in DEPTHS if r <= R)
    print("  %-5s some depth 2..%d violated: %d/%d = %.3f | per depth r:count  %s" % (tag, R, anyv, k, anyv / k, per))
    print("  %-5s K* quantiles 50%%=%.4f 90%%=%.4f max=%.4f | largest y=eta^2/n: median=%.3f max=%.3f"
          % (tag, kst[k // 2], kst[min(k - 1, (9 * k) // 10)], kst[-1], tops[k // 2], tops[-1]))
    return anyv, tops, kst


def cell(n, bits, count, R, jobs, with_model):
    ps = primes_after(n, bits, count)
    if not ps:
        raise SystemExit(
            "no prime p == 1 (mod %d) in [2^%d, 2^%d): the cell scans nothing"
            % (n, bits - 1, bits))
    with Pool(jobs) as pool:
        res = pool.map(_job, [(n, p, R, with_model) for p in ps], chunksize=1)
    theta = math.log(n) / math.log(ps[len(ps) // 2])
    N = (ps[0] - 1) // n
    print("# cell n=%d  p in [%d, %d]  (%d primes, log2 p ~ %d)  theta=%.3f  cosets N~%d  ln N=%.2f"
          % (n, ps[0], ps[-1], len(ps), bits, theta, N, math.log(N)))
    obs = [o for _, o, _ in res]
    E0 = char0_energies(n, R)
    a_o, t_o, k_o = summarize("obs", obs, R, n, ps, E0)
    marg = min(abs(s["m"][r] - 1) for s in obs for r in range(2, R + 1))
    print("  obs   min |m_r - 1| over primes and depths = %.3e" % marg)
    if with_model:
        mod = [m for _, _, m in res]
        a_m, t_m, k_m = summarize("model", mod, R, n, ps, E0)
        gt = sum(1 for x in t_o for z in t_m if x > z) / (len(t_o) * len(t_m))
        gk = sum(1 for x in k_o for z in k_m if x > z) / (len(k_o) * len(k_m))
        se = math.sqrt(1.0 / (6 * len(t_o)))
        print("  P(largest y: obs > model) = %.3f, P(K*: obs > model) = %.3f  (0.5 if same law; s.e. ~ %.3f)"
              % (gt, gk, se))
    worst = max(((max(s["m"][r] ** (1.0 / r) for r in range(2, R + 1)), p) for p, s, _ in res))
    print("  largest K* = %.4f at p=%d" % worst)
    # Gumbel (Gaussian) prediction for the largest y = eta^2/n over N independent chi^2_1 values:
    # P(max <= t) = (1 - erfc(sqrt(t/2)))^N.  Quantiles at the median N of the cell.
    Nm = (ps[len(ps) // 2] - 1) // n

    def q_max(u):
        lo, hi = 0.0, 200.0
        for _ in range(200):
            t = 0.5 * (lo + hi)
            if Nm * math.log1p(-math.erfc(math.sqrt(t / 2))) < math.log(u):
                lo = t
            else:
                hi = t
        return 0.5 * (lo + hi)
    tops = sorted(o["top"][0] for o in obs)
    k = len(tops)
    frac_above = sum(1 for t in tops if t > q_max(0.99)) / k
    print("  Gumbel chi^2_1 law for max y at N=%d: 10%%=%.3f 50%%=%.3f 90%%=%.3f 99%%=%.3f | obs max y:"
          " 10%%=%.3f 50%%=%.3f 90%%=%.3f | obs fraction above the Gumbel 99%% point = %.3f"
          % (Nm, q_max(0.1), q_max(0.5), q_max(0.9), q_max(0.99), tops[k // 10], tops[k // 2],
             tops[min(k - 1, (9 * k) // 10)], frac_above))


def validate():
    import sys
    sys.path.insert(0, ".")
    from s16_l08_dc_fluctuation import energies_exact
    for n, p, R in ((64, 62017, 8), (64, 399937, 8), (256, 1002241, 6), (2048, 4206593, 5), (4096, 4202497, 5)):
        if not is_prime(p) or (p - 1) % n:
            q = p - (p % n) + 1
            while not is_prime(q):
                q += n
            p = q
        E = energies_exact(n, p, R)
        s = stats(periods(n, p), n, p, R, True)
        err = 0.0
        for r in range(1, R + 1):
            exact = (p * E[r] - n ** (2 * r)) / (p * dfact(r) * n ** r)
            err = max(err, abs(s["m"][r] - exact) / exact)
        print("validate n=%d p=%d depths 1..%d: max relative error of m_r against exact integers = %.2e; m_2=%.6f m_%d=%.6f"
              % (n, p, R, err, s["m"][2], R, s["m"][R]))
        assert err < 1e-9


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--validate", action="store_true")
    ap.add_argument("--cell", action="append", default=[])
    ap.add_argument("--R", type=int, default=30)
    ap.add_argument("--jobs", type=int, default=4)
    ap.add_argument("--nomodel", action="store_true")
    a = ap.parse_args()
    # Refuse out-of-domain arguments instead of a vacuous or crashing
    # scan: no --cell and no --validate exited 0 having checked
    # nothing; --R < 2 leaves depths 2..R empty, so summarize() died
    # on max() of an empty range; --jobs < 1 died inside Pool(); a
    # cell whose n is not a power of two is not mu_n (eta_c is only
    # real because -1 is in mu_n), so its periods are not the ones
    # the header claims; bits above 31 leaves the p < 2^31 domain
    # above; count < 1 finds no prime and cell() indexed an empty
    # list.  A malformed --cell spec is a usage error, not a traceback.
    if not a.validate and not a.cell:
        ap.error("nothing to do: pass --validate and/or at least one --cell")
    if a.R < 2:
        ap.error("--R must be at least 2 (depths run 2..R), got %d" % a.R)
    if a.jobs < 1:
        ap.error("--jobs must be at least 1, got %d" % a.jobs)
    cells = []
    for spec in a.cell:
        try:
            n, bits, count = (int(t) for t in spec.split(":"))
        except ValueError:
            ap.error("--cell must be n:bits:count, got %r" % spec)
        if n < 2 or n & (n - 1):
            ap.error("--cell n must be a power of two at least 2, got %d" % n)
        if bits < 2 or bits > 31 or (1 << bits) <= n:
            ap.error("--cell bits must satisfy 2 <= bits <= 31 and "
                     "2^bits > n, got bits=%d for n=%d" % (bits, n))
        if count < 1:
            ap.error("--cell count must be at least 1, got %d" % count)
        cells.append((n, bits, count))
    global np, char0_energies
    import numpy as np
    from s16_l08_dc_fluctuation import char0_energies
    if a.validate:
        validate()
    for n, bits, count in cells:
        cell(n, bits, count, a.R, a.jobs, not a.nomodel)


if __name__ == "__main__":
    main()
