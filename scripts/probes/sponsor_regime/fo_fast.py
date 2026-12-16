"""Fast first-order optimiser at n = 2^30 (float screening, exact verification).

LIST: minimise A s.t. C0(A) > R0 (slot surplus as h -> infinity, all columns positive) and
      tight cost C(A) <= Cmax (CarbonListTightFirstOrder.tightCostHolds).
MCA : minimise A s.t. exists h with slot surplus at height h and squarefree charge <= B
      (ScaledSquarefreeSafety.charge at b = 1, N0 = n).
"""

import sys as _sys

if __name__ == "__main__" and (len(_sys.argv) != 4):
    _sys.exit("usage: fo_fast.py MODE CMAX MS")
if __name__ == "__main__":
    try:
        _cmax = int(_sys.argv[2])
        _ms = [int(x) for x in _sys.argv[3].split(",")]
    except ValueError:
        _sys.exit("usage: fo_fast.py MODE CMAX MS")
    if _sys.argv[1] != "list" or _cmax < 0 or not _ms or any(_m < 1 for _m in _ms) or len(set(_ms)) != len(_ms):
        _sys.exit("usage: fo_fast.py MODE CMAX MS")

import sys
import numpy as np
from fractions import Fraction as Fr
from math import sqrt
from hdcore import cappedTent, rowSlots, columnSlots, tight_cost_C, sq_charge, tsub
from fo_opt import a1, beta1, RATES, n


def tent_vec(L, w):
    # cappedTent(L, w) = w*(L+1-w) if 2w <= L+1 else (L+1)^2 // 4
    a = w * np.clip(L + 1 - w, 0, None)
    b = (L + 1) ** 2 // 4
    return np.where(2 * w <= L + 1, a, b)


def arrays(m, M, tmax):
    t = np.arange(tmax + 1, dtype=np.int64)
    w = np.minimum(t, M) + 1
    L = np.clip(m - np.clip(t - M, 0, None), 0, None)
    r = tent_vec(L, w).astype(np.float64)
    wf = w.astype(np.float64)
    tf = t.astype(np.float64)
    return dict(R=np.cumsum(r), RT=np.cumsum(tf * r), S0=np.cumsum(wf), S1=np.cumsum(tf * wf),
                S2=np.cumsum(tf * tf * wf))


def U_vec(k, mu, M):
    d = (mu - M).astype(np.float64)
    Mf = float(M)
    return k * (d * (2 * Mf * Mf + Mf) + Mf * (Mf + 1) * (2 * Mf + 1) / 3 - Mf * (Mf + 1))


def Z_vec(mu, M):
    d = np.clip(mu - M, 0, None).astype(np.float64)
    return d * (d + 1) / 2


def list_scan(k, m, Mlist, Cmax, mu_extra=0.15):
    R = k / n
    a = a1(R)
    tmax = int(m * min(1.0, a + 0.05) / R) + 5
    best = None
    for M in Mlist:
        ar = arrays(m, M, tmax)
        mu = np.arange(M + 1, tmax + 1)
        Rm = ar['R'][mu]; S0 = ar['S0'][mu]; S1 = ar['S1'][mu]
        Amin = np.floor((n * Rm + k * S1) / (m * S0)) + 1
        Amin = np.maximum(Amin, np.floor(k * mu / m) + 1)
        if Cmax is not None:
            U = U_vec(k, mu, M); Z = Z_vec(mu, M)
            denom = Cmax * float(n) - Z
            Ab = np.where(denom > 0, k + np.ceil(U * (n - k) / np.maximum(denom, 1)), np.inf)
            Af = np.maximum(Amin, Ab)
        else:
            Af = Amin
        i = int(np.argmin(Af))
        if best is None or Af[i] < best[0]:
            best = (float(Af[i]), m, M, int(mu[i]))
    return best


def exact_list(k, A, m, M, mu, Cmax):
    """Exact: smallest A' near A satisfying everything, plus verification."""
    def ok(A):
        C0 = sum((min(t, M) + 1) * tsub(m * A, k * t) for t in range(mu + 1))
        R0 = sum(n * cappedTent(tsub(m, tsub(t, M)), min(t, M) + 1) for t in range(mu + 1))
        if C0 <= R0 or m * A <= k * mu:
            return False
        if Cmax is not None and tight_cost_C(n, k, A, mu, M) > Cmax:
            return False
        return True
    A = int(A)
    while not ok(A):
        A += 1
    while A > 1 and ok(A - 1):
        A -= 1
    # pick h and verify the literal slot inequality
    C0 = sum((min(t, M) + 1) * tsub(m * A, k * t) for t in range(mu + 1))
    C1 = sum(t * (min(t, M) + 1) * tsub(m * A, k * t) for t in range(mu + 1))
    R0 = sum(n * cappedTent(tsub(m, tsub(t, M)), min(t, M) + 1) for t in range(mu + 1))
    R1 = sum(t * n * cappedTent(tsub(m, tsub(t, M)), min(t, M) + 1) for t in range(mu + 1))
    h = max(mu, (C1 - R1) // (C0 - R0) + 1)
    assert rowSlots(n, m, M, mu, h) < columnSlots(k, A, m, M, mu, h)
    return A, h, tight_cost_C(n, k, A, mu, M)


def optimise_list(k, Cmax, ms):
    R = k / n
    a = a1(R); b = beta1(R, a)
    best = None
    for m in ms:
        M0 = round(b * m)
        w = max(4, m // 30)
        res = list_scan(k, m, range(max(1, M0 - w), M0 + w + 1), Cmax)
        # refine M by single steps around res
        if res and (best is None or res[0] < best[0]):
            best = res
    return best


# ------------------------------------------------------------------ MCA (squarefree)
def mca_scan(k, m, Mlist, B, mus=None):
    """For each (M, mu): least A with surplus at some h and charge(h) <= B.  Float screen."""
    R = k / n
    a = a1(R)
    tmax = int(m * min(1.0, a + 0.05) / R) + 5
    best = None
    for M in Mlist:
        ar = arrays(m, M, tmax)
        mulist = mus if mus is not None else range(M + 1, tmax + 1)
        for mu in mulist:
            Rm = ar['R'][mu]; RT = ar['RT'][mu]; S0 = ar['S0'][mu]; S1 = ar['S1'][mu]; S2 = ar['S2'][mu]

            def feas(A):
                if m * A <= k * mu:
                    return False
                C0 = m * A * S0 - k * S1
                C1 = m * A * S1 - k * S2
                d0 = C0 - n * Rm
                if d0 <= 0:
                    return False
                d1 = C1 - n * RT
                h = max(mu, np.floor(d1 / d0) + 1)
                th = (n - k) / (A - k)
                f = mu * (2 * M + 1); g = h * (2 * M + 1)
                ch = ((2 * f - 1) * g + th * (g + f + 4 * k * f * g) + n * f
                      + (48 * k * k * h + 16 * k) * th * th * mu * M + 8 * k * n * th * mu * M)
                return ch <= B
            lo = max(np.floor((n * Rm + k * S1) / (m * S0)) + 1, np.floor(k * mu / m) + 1)
            hi = lo
            step = 1.0
            while not feas(hi):
                hi += step; step *= 2
                if hi > n:
                    break
            if hi > n:
                continue
            while hi - lo > 1:
                mid = np.floor((lo + hi) / 2)
                if feas(mid):
                    hi = mid
                else:
                    lo = mid
            A = hi
            if best is None or A < best[0]:
                best = (A, m, M, mu)
    return best


def exact_mca(k, A, m, M, mu, B):
    def check(A):
        C0 = sum((min(t, M) + 1) * tsub(m * A, k * t) for t in range(mu + 1))
        C1 = sum(t * (min(t, M) + 1) * tsub(m * A, k * t) for t in range(mu + 1))
        R0 = sum(n * cappedTent(tsub(m, tsub(t, M)), min(t, M) + 1) for t in range(mu + 1))
        R1 = sum(t * n * cappedTent(tsub(m, tsub(t, M)), min(t, M) + 1) for t in range(mu + 1))
        d0 = C0 - R0
        if d0 <= 0 or m * A <= k * mu:
            return None
        d1 = C1 - R1
        h = max(mu, d1 // d0 + 1)
        while (h + 1) * d0 - d1 <= 0:
            h += 1
        ch = sq_charge(n, k, mu, M, h, Fr(n - k, A - k))
        if ch <= B:
            return h, ch
        return None
    A = int(A)
    while check(A) is None:
        A += 1
    while check(A - 1) is not None:
        A -= 1
    h, ch = check(A)
    assert rowSlots(n, m, M, mu, h) < columnSlots(k, A, m, M, mu, h)
    return A, h, ch


if __name__ == "__main__":
    mode = sys.argv[1]
    if mode == "list":
        Cmax = int(sys.argv[2])
        for (den, k) in RATES:
            R = k / n
            ms = [int(x) for x in sys.argv[3].split(',')]
            best = optimise_list(k, Cmax, ms)
            A, m, M, mu = best
            # local refinement in m
            for dm in [-40, -20, -10, -5, 5, 10, 20, 40]:
                r = optimise_list(k, Cmax, [m + dm])
                if r and r[0] < best[0]:
                    best = r
            A, m, M, mu = best
            Ae, h, C = exact_list(k, A, m, M, mu, Cmax)
            print(f"LIST rate 1/{den} Cmax={Cmax}: m={m} M={M} mu={mu} h={h} A={Ae} e={n-Ae} radius={(n-Ae)/n:.6f} C={C} (C*n bits {(C*n).bit_length()})")
            sys.stdout.flush()
