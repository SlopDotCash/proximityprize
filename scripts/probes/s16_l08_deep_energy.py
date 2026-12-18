#!/usr/bin/env python3
"""s16_l08_deep_energy.py -- exact deep DC-subtracted energies of mu_n in F_p (lane 08).

Object.  n = 2^m, p == 1 (mod n) prime, G = mu_n < F_p^x, g a primitive n-th root.
    E_r(p)  = #{(x,y) in G^r x G^r : sum x = sum y}                    (in-tree `rEnergy G r`)
    Wick_r  = (2r-1)!! n^r
    DC ratio  m_r = (p E_r - n^(2r)) / (p Wick_r)      (in-tree `DCEnergyBound G r`  <=>  m_r <= 1)

System-count translation used here (exact).  Since -1 = g^(n/2), a 2r-term signed relation is a
2r-step simple-random-walk path in Z^(n/2) (steps +-e_j, e_j <-> g^j), and it is a solution in F_p
iff its endpoint v lies in the index-p sublattice
    Lambda_p = { v in Z^(n/2) : sum_j v_j g^j == 0 (mod p) }           (the prime ideal over p in Z[zeta_n]).
Hence
    E_r(p) = sum_{v in Lambda_p, |v|_1 <= 2r}  W_{2r}(v),   W_N(v) = #{N-step walks 0 -> v in Z^(n/2)},
and W_{2r}(0) is the characteristic-zero energy.  The probe enumerates Lambda_p in the l1-ball of
radius 2R by meet-in-the-middle on the two coordinate halves and evaluates W exactly through the
exponential generating function prod_j I_{|v_j|}(2t) (integer binomial convolutions).

Everything is exact integer arithmetic.  `--selftest` cross-checks the lattice method against the
direct r-fold convolution of the indicator of G in F_p (CRT-free Python integers) on small primes.

Depth window: G81 (`_G81DeepRungDCRecovery.lean`) seals DCEnergyBound once (2r-1)!! >= n^r, so only
r <= R_open(n) is open: R_open(8) = 10, R_open(16) = 21, R_open(32) = 43.

Usage:
    python3 s16_l08_deep_energy.py --selftest
    python3 s16_l08_deep_energy.py --n 16 --scales 21:33 --per-scale 24 --jobs 8
    python3 s16_l08_deep_energy.py --n 16 --structured
Needs numpy.
"""
import argparse
import math
import sys
from fractions import Fraction
from functools import lru_cache
from multiprocessing import Pool

import numpy as np

# ----------------------------------------------------------------------------- arithmetic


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


def prim_root_of_unity(p, n):
    """Smallest-base primitive n-th root of unity mod p (n a power of two, n | p-1)."""
    a = 2
    while pow(a, (p - 1) // 2, p) != p - 1:
        a += 1
    g = pow(a, (p - 1) // n, p)
    assert pow(g, n // 2, p) == p - 1
    return g


def double_factorial_odd(r):
    out = 1
    for k in range(1, 2 * r, 2):
        out *= k
    return out


def r_open(n):
    r = 1
    while double_factorial_odd(r) < n ** r:
        r += 1
    return r - 1


# ----------------------------------------------------------------------------- walk counts


@lru_cache(maxsize=None)
def binom_row(D):
    return [math.comb(D, i) for i in range(D + 1)]


@lru_cache(maxsize=None)
def walk_series_1d(k, N):
    """a[D] = #{D-step +-1 walks on Z from 0 to k}, D = 0..N."""
    out = [0] * (N + 1)
    for D in range(k, N + 1):
        if (D - k) % 2 == 0:
            out[D] = math.comb(D, (D - k) // 2)
    return tuple(out)


def egf_mul(a, b, N):
    """Binomial convolution c[D] = sum_i C(D,i) a[i] b[D-i] (walks in a product lattice)."""
    c = [0] * (N + 1)
    ia = [i for i, x in enumerate(a) if x]
    ib = [i for i, x in enumerate(b) if x]
    for i in ia:
        ai = a[i]
        for j in ib:
            D = i + j
            if D > N:
                break
            c[D] += binom_row(D)[i] * ai * b[j]
    return c


@lru_cache(maxsize=None)
def walk_series(pattern, N):
    """a[D] = #{D-step walks in Z^len(pattern) from 0 to a vector with |coords| = pattern}."""
    out = [0] * (N + 1)
    out[0] = 1
    for k in pattern:
        out = egf_mul(out, walk_series_1d(k, N), N)
    return tuple(out)


# ----------------------------------------------------------------------------- lattice method

_BALL_CACHE = {}


def l1_ball(h, R):
    """All integer vectors of Z^h with l1 norm <= R; returns (vecs int16 (N,h), norms int16)."""
    key = (h, R)
    if key in _BALL_CACHE:
        return _BALL_CACHE[key]
    if h == 1:
        v = np.arange(-R, R + 1, dtype=np.int16).reshape(-1, 1)
        res = (v, np.abs(v[:, 0]))
    else:
        h1 = h // 2
        h2 = h - h1
        va, na = l1_ball(h1, R)
        vb, nb = l1_ball(h2, R)
        order = np.argsort(nb, kind="stable")
        vb, nb = vb[order], nb[order]
        cut = np.searchsorted(nb, R - na, side="right")  # number of b allowed for each a
        tot = int(cut.sum())
        ia = np.repeat(np.arange(len(na)), cut)
        start = np.cumsum(cut) - cut
        ib = np.arange(tot) - np.repeat(start, cut)
        v = np.concatenate([va[ia], vb[ib]], axis=1)
        res = (v, (na[ia] + nb[ib]).astype(np.int16))
    _BALL_CACHE[key] = res
    return res


_PAT_CACHE = {}


def half_patterns(h, R):
    """Pattern ids (sorted |coords|) for every vector of l1_ball(h, R)."""
    key = (h, R)
    if key in _PAT_CACHE:
        return _PAT_CACHE[key]
    v, _ = l1_ball(h, R)
    a = np.sort(np.abs(v.astype(np.int64)), axis=1)
    code = np.zeros(len(a), dtype=np.int64)
    for j in range(h):
        code = code * (R + 1) + a[:, j]
    uniq, inv = np.unique(code, return_inverse=True)
    pats = []
    for c in uniq.tolist():
        t = []
        for _ in range(h):
            t.append(c % (R + 1))
            c //= R + 1
        pats.append(tuple(sorted(t)))
    _PAT_CACHE[key] = (pats, inv.astype(np.int64))
    return _PAT_CACHE[key]


def lattice_energy(n, p, R, g=None):
    """Exact E_r(mu_n; F_p) for r = 0..R via the ideal-lattice walk expansion.

    Returns (E list, E0 list (char 0), number of nonzero lattice vectors used, min l1 norm of one).
    """
    d = n // 2
    h = d // 2
    N = 2 * R
    if g is None:
        g = prim_root_of_unity(p, n)
    v, nrm = l1_ball(h, N)
    pats, pid = half_patterns(h, N)
    gp = [pow(g, j, p) for j in range(d)]
    lo = np.zeros(len(v), dtype=np.int64)
    hi = np.zeros(len(v), dtype=np.int64)
    for j in range(h):
        lo = (lo + v[:, j].astype(np.int64) * gp[j]) % p
        hi = (hi + v[:, j].astype(np.int64) * gp[h + j]) % p
    order = np.argsort(hi, kind="stable")
    his = hi[order]
    tgt = (-lo) % p
    left = np.searchsorted(his, tgt, side="left")
    right = np.searchsorted(his, tgt, side="right")
    cnt = right - left
    tot = int(cnt.sum())
    il = np.repeat(np.arange(len(v)), cnt)
    start = np.cumsum(cnt) - cnt
    ih = order[np.repeat(left, cnt) + (np.arange(tot) - np.repeat(start, cnt))]
    nsum = nrm[il].astype(np.int64) + nrm[ih].astype(np.int64)
    keep = (nsum <= N) & (nsum % 2 == 0)
    il, ih, nsum = il[keep], ih[keep], nsum[keep]
    nz = nsum > 0
    n_nonzero = int(nz.sum())
    min_norm = int(nsum[nz].min()) if n_nonzero else None
    K = len(pats)
    pair = pid[il] * K + pid[ih]
    upair, ucnt = np.unique(pair, return_counts=True)
    # S[D] = sum over lattice vectors of #{D-step walks to v}
    by_low = {}
    for code, c in zip(upair.tolist(), ucnt.tolist()):
        by_low.setdefault(code // K, []).append((code % K, c))
    S = [0] * (N + 1)
    for pl, lst in by_low.items():
        acc = [0] * (N + 1)
        for ph, c in lst:
            ws = walk_series(pats[ph], N)
            for D in range(N + 1):
                if ws[D]:
                    acc[D] += c * ws[D]
        prod = egf_mul(walk_series(pats[pl], N), acc, N)
        for D in range(N + 1):
            S[D] += prod[D]
    E = [S[2 * r] for r in range(R + 1)]
    zero = walk_series(tuple([0] * d), N)
    E0 = [zero[2 * r] for r in range(R + 1)]
    return E, E0, n_nonzero, min_norm


def direct_energy(n, p, R):
    """Exact E_r by r-fold convolution of 1_G on Z/p (Python integers, object arrays)."""
    g = prim_root_of_unity(p, n)
    G = [pow(g, j, p) for j in range(n)]
    rep = np.zeros(p, dtype=object)
    rep[0] = 1
    E = [1]
    for _ in range(R):
        new = np.zeros(p, dtype=object)
        for x in G:
            new = new + np.roll(rep, x)
        rep = new
        E.append(int((rep * rep).sum()))
    return E


# ----------------------------------------------------------------------------- reporting


def analyse(n, p, R):
    E, E0, nvec, minnorm = lattice_energy(n, p, R)
    rows = []
    for r in range(1, R + 1):
        wick = double_factorial_odd(r) * n ** r
        m = Fraction(p * E[r] - n ** (2 * r), p * wick)
        raw = Fraction(E[r], wick)
        wrap = Fraction(p * (E[r] - E0[r]), n ** (2 * r))
        rows.append((r, m, raw, wrap, E[r] - E0[r]))
    onset = next((r for r, _, _, _, w in rows if w > 0), None)
    mmax = max(rows, key=lambda t: t[1])
    viol = [r for r, m, _, _, _ in rows if m > 1]
    return dict(n=n, p=p, theta=math.log(n) / math.log(p), rows=rows, onset=onset,
                argmax=mmax[0], mmax=mmax[1], viol=viol, nvec=nvec, minnorm=minnorm)


def fmt_summary(res):
    lnp = math.log(res["p"])
    r_ln = min(len(res["rows"]), max(1, round(lnp)))
    m_ln = float(res["rows"][r_ln - 1][1])
    wrapR = float(res["rows"][-1][3])
    return ("n=%d p=%d theta=%.4f onset=%s minl1=%s nvec=%d  max_r m_r=%.6f at r=%d  "
            "m_(r=ln p=%d)=%.6f  pW_R/n^2R=%.6f  violations=%s" % (
                res["n"], res["p"], res["theta"], res["onset"], res["minnorm"], res["nvec"],
                float(res["mmax"]), res["argmax"], r_ln, m_ln, wrapR, res["viol"] or "none"))


def _job(args):
    n, p, R = args
    return analyse(n, p, R)


def primes_from(start, n, count):
    out = []
    q = start - (start % n) + 1
    if q < start:
        q += n
    while len(out) < count:
        if is_prime(q):
            out.append(q)
        q += n
    return out


def structured_primes(n, lo, hi):
    """Primes p == 1 (mod n) in [lo, hi] dividing a^(n/2) + b^(n/2), small a > b >= 1 coprime:
    then g = a/b is a primitive n-th root with the two-term relation b*g - a == 0 (l1 norm a+b)."""
    out = {}
    for a in range(2, 200):
        for b in range(1, a):
            if math.gcd(a, b) != 1:
                continue
            val = a ** (n // 2) + b ** (n // 2)
            if val < lo:
                continue
            # trial factor by small cofactors only (p large)
            for c in range(1, 20000):
                if val % c == 0:
                    q = val // c
                    if lo <= q <= hi and q % n == 1 and is_prime(q):
                        out.setdefault(q, (a, b))
    return sorted(out.items())


class _SingleValueAction(argparse.Action):
    """Store one value, refusing a repeated option.

    Plain ``store`` is last-wins, so a repeated option silently
    re-aims the run at the second value and drops the first. Each
    such option names one value, so a second spelling is ambiguous,
    not an override. Seen options are tracked on the parser, not the
    namespace, so ``vars(args)`` stays exactly the declared options.
    """

    def __call__(self, parser, namespace, values, option_string=None):
        seen = getattr(parser, "_seen_single_options", None)
        if seen is None:
            seen = set()
            parser._seen_single_options = seen
        if self.dest in seen:
            parser.error(f"argument {option_string}: may only be given once")
        seen.add(self.dest)
        setattr(namespace, self.dest, values)


class _SingleFlagAction(argparse.Action):
    """Store ``True``, refusing a repeated flag.

    Plain ``store_true`` silently accepts a duplicated flag, so a
    duplicated flag in a scripted invocation is indistinguishable from
    a single deliberate one. The flag names one switch, so a second
    spelling is ambiguous, not an override.
    """

    def __init__(self, option_strings, dest, default=False, required=False,
                 help=None):
        super().__init__(
            option_strings=option_strings, dest=dest, nargs=0,
            const=True, default=default, required=required, help=help,
        )

    def __call__(self, parser, namespace, values, option_string=None):
        seen = getattr(parser, "_seen_single_options", None)
        if seen is None:
            seen = set()
            parser._seen_single_options = seen
        if self.dest in seen:
            parser.error(f"argument {option_string}: may only be given once")
        seen.add(self.dest)
        setattr(namespace, self.dest, True)


def main():
    ap = argparse.ArgumentParser(allow_abbrev=False)
    ap.add_argument("--n", action=_SingleValueAction, type=int, default=16)
    ap.add_argument("--R", action=_SingleValueAction, type=int, default=0, help="max depth (default: G81 open window)")
    ap.add_argument("--scales", action=_SingleValueAction, default="", help="lo:hi exponents e; primes taken just above 2^e")
    ap.add_argument("--per-scale", action=_SingleValueAction, type=int, default=8)
    ap.add_argument("--primes", action=_SingleValueAction, default="", help="comma list of explicit primes")
    ap.add_argument("--structured", action=_SingleFlagAction)
    ap.add_argument("--jobs", action=_SingleValueAction, type=int, default=4)
    ap.add_argument("--verbose", action=_SingleFlagAction, help="print the per-depth table")
    ap.add_argument("--selftest", action=_SingleFlagAction)
    a = ap.parse_args()

    if a.selftest:
        ok = True
        for n, p, R in [(8, 17, 10), (8, 97, 10), (8, 1009, 10), (8, 65537, 10),
                        (16, 17, 5), (16, 97, 6), (16, 257, 7), (16, 7937, 9),
                        (16, 65537, 8), (32, 97, 3), (32, 257, 3), (32, 7937, 4)]:
            El, E0, nvec, mn = lattice_energy(n, p, R)
            Ed = direct_energy(n, p, R)
            good = El == Ed
            ok &= good
            print("selftest n=%d p=%d R=%d lattice==direct: %s (nonzero lattice vectors %d, E_R=%d)"
                  % (n, p, R, good, nvec, El[R]))
        # char-0 anchor: E_2 = 3n^2 - 3n, E_3 = 15n^3 - 45n^2 + 40n (antipodal Lam-Leung counts)
        for n in (8, 16, 32):
            z = walk_series(tuple([0] * (n // 2)), 6)
            good = z[4] == 3 * n * n - 3 * n and z[6] == 15 * n ** 3 - 45 * n * n + 40 * n
            ok &= good
            print("selftest char-0 n=%d: E_2=%d E_3=%d closed forms: %s" % (n, z[4], z[6], good))
        print("SELFTEST", "PASS" if ok else "FAIL")
        sys.exit(0 if ok else 1)

    n = a.n
    R = a.R or r_open(n)
    plist = []
    if a.primes:
        plist += [int(x) for x in a.primes.split(",")]
    if a.scales:
        lo, hi = [int(x) for x in a.scales.split(":")]
        for e in range(lo, hi + 1):
            plist += primes_from(2 ** e, n, a.per_scale)
    tags = {}
    if a.structured:
        lo, hi = 2 ** 14, 2 ** 40
        for q, ab in structured_primes(n, lo, hi):
            tags[q] = "structured %d*g=%d" % (ab[1], ab[0])
            plist.append(q)
    plist = sorted(set(plist))
    print("# n=%d  depths 1..%d (G81 open window: r <= %d)  primes=%d" % (n, R, r_open(n), len(plist)))
    l1_ball(n // 4, 2 * R)
    half_patterns(n // 4, 2 * R)
    with Pool(a.jobs) as pool:
        results = pool.map(_job, [(n, p, R) for p in plist], chunksize=1)
    worst = None
    nviol = 0
    for res in results:
        tag = tags.get(res["p"], "")
        print((fmt_summary(res) + " " + tag).rstrip())
        if a.verbose:
            for r, m, raw, wrap, w in res["rows"]:
                print("    r=%2d  m_r=%.6f  E_r/Wick=%.6e  pW_r/n^2r=%.6f" % (
                    r, float(m), float(raw), float(wrap)))
        if res["viol"]:
            nviol += 1
        if worst is None or res["mmax"] > worst["mmax"]:
            worst = res
    print("# SUMMARY n=%d primes=%d  primes with a violated depth=%d  sup m_r=%.6f (p=%d, r=%d, theta=%.4f)"
          % (n, len(results), nviol, float(worst["mmax"]), worst["p"], worst["argmax"], worst["theta"]))


if __name__ == "__main__":
    main()
