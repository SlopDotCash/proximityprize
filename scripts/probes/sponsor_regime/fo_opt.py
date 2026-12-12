"""First-order optimisation at n = 2^30 of the kernel-checked arithmetic.

LIST  (CarbonListTightFirstOrder.tight_interleaved_list_of_slots at b = 1, N = n):
    rowSlots n m M mu h < columnSlots k A m M mu h,  tightCostHolds n k A mu M C,  C*n <= B.
    h is free for lists (the list weight does not involve h).
MCA   (ScaledSquarefreeSafety.error_of_squarefree_slots at b = 1, N0 = n, any real K):
    same slot inequality at height h, and charge(n,k,mu,M,h,theta) <= B, theta=(n-k)/(A-k).

Usage: python3 fo_opt.py list|mca|limit
"""
import sys
from fractions import Fraction as Fr
from math import sqrt, floor
from hdcore import (cappedTent, rowSlots, columnSlots, tight_cost_C, sq_charge, tsub,
                    tightOrderOneUnits, tightOrderZeroUnits)

n = 2 ** 30
RATES = [(2, 2 ** 29), (4, 2 ** 28), (8, 2 ** 27), (16, 2 ** 26)]


def a1(R):
    return (3 * R + 2 * sqrt(R * (5 - R) * (2 - R))) / (8 - R)


def beta1(R, a):
    return 3 * (1 - a) / (2 * (2 - R))


def U_closed(k, mu, M):
    if M == 0 or mu == 0:
        return 0
    if mu == M:
        return tightOrderOneUnits(k, mu, M)
    d = mu - M
    return k * (d * (2 * M * M + M) + M * (M + 1) * (2 * M + 1) // 3 - M * (M + 1))


def cost_C(k, A, mu, M):
    Z = tightOrderZeroUnits(mu, M)
    U = U_closed(k, mu, M)
    num = Z * (A - k) + U * (n - k)
    den = n * (A - k)
    return -(-num // den)


class MM:
    """Prefix data for fixed (m, M) over t = 0..tmax."""

    def __init__(self, m, M, tmax):
        self.m, self.M = m, M
        R = [0]; S0 = [0]; S1 = [0]; RT = [0]
        for t in range(tmax + 1):
            w = min(t, M) + 1
            r = cappedTent(tsub(m, tsub(t, M)), w)
            R.append(R[-1] + r); RT.append(RT[-1] + t * r)
            S0.append(S0[-1] + w); S1.append(S1[-1] + t * w)
        self.R, self.RT, self.S0, self.S1 = R, RT, S0, S1

    def sums(self, mu):
        # sums over t = 0..mu
        return self.R[mu + 1], self.RT[mu + 1], self.S0[mu + 1], self.S1[mu + 1]


def list_Amin(k, mm, mu):
    """Least A with C0(A) > R0 and m*A > k*mu (all columns positive)."""
    R, RT, S0, S1 = mm.sums(mu)
    m = mm.m
    R0 = n * R
    # C0(A) = m*A*S0 - k*S1 > R0
    A = (R0 + k * S1) // (m * S0) + 1
    A = max(A, (k * mu) // m + 1)
    return A


def best_list(k, Cmax, m, Mwin=None, muwin=None, R=None):
    """Optimise (M, mu) at fixed m for the list problem under budget C <= Cmax."""
    if R is None:
        R = k / n
    a = a1(R)
    b = beta1(R, a)
    M0 = max(1, round(b * m))
    mu0 = int(m * a / R)
    Mr = range(max(1, M0 - (Mwin or max(3, m // 20))), M0 + (Mwin or max(3, m // 20)) + 1)
    best = None
    tmax = mu0 + (muwin or max(5, m // 10)) + 2
    for M in Mr:
        mm = MM(m, M, tmax)
        for mu in range(max(M, mu0 - (muwin or max(5, m // 10))), tmax - 1):
            A = list_Amin(k, mm, mu)
            if A > n:
                continue
            C = cost_C(k, A, mu, M)
            if Cmax is not None and C > Cmax:
                # try raising A to lower the cost: C decreases in A; find least A' >= A with cost <= Cmax
                lo, hi = A, n
                if cost_C(k, hi, mu, M) > Cmax:
                    continue
                while lo < hi:
                    mid = (lo + hi) // 2
                    if cost_C(k, mid, mu, M) <= Cmax:
                        hi = mid
                    else:
                        lo = mid + 1
                A = lo
                C = cost_C(k, A, mu, M)
            if best is None or A < best[0]:
                best = (A, m, M, mu, C)
    return best


def verify_list(k, A, m, M, mu, Cmax):
    # choose h with the slot inequality and verify literally
    C0 = sum((min(t, M) + 1) * tsub(m * A, k * t) for t in range(mu + 1))
    C1 = sum(t * (min(t, M) + 1) * tsub(m * A, k * t) for t in range(mu + 1))
    R0 = sum(n * cappedTent(tsub(m, tsub(t, M)), min(t, M) + 1) for t in range(mu + 1))
    R1 = sum(t * n * cappedTent(tsub(m, tsub(t, M)), min(t, M) + 1) for t in range(mu + 1))
    assert C0 > R0
    h = max(mu, (C1 - R1) // (C0 - R0) + 1)
    while not (rowSlots(n, m, M, mu, h) < columnSlots(k, A, m, M, mu, h)):
        h += 1
    C = tight_cost_C(n, k, A, mu, M)
    ok = (Cmax is None) or (C <= Cmax)
    return h, C, ok


# ------------------------------------------------------------------ MCA
def mca_feasible(k, A, mm, mu, B):
    """Is there h >= mu with slot surplus at height h and charge <= B?  Return least such h."""
    R, RT, S0, S1 = mm.sums(mu)
    m, M = mm.m, mm.M
    C0 = m * A * S0 - k * S1
    C1 = m * A * S1 - k * sum_t2(mm, mu)
    R0 = n * R
    R1 = n * RT
    d0 = C0 - R0
    if d0 <= 0:
        return None
    d1 = C1 - R1
    h = max(mu, d1 // d0 + 1) if d1 >= 0 else mu
    while (h + 1) * d0 - d1 <= 0:
        h += 1
    th = Fr(n - k, A - k)
    ch = sq_charge(n, k, mu, M, h, th)
    if ch <= B:
        return h, ch
    return None


_t2cache = {}


def sum_t2(mm, mu):
    key = (id(mm), mu)
    if key in _t2cache:
        return _t2cache[key]
    M = mm.M
    s = sum(t * t * (min(t, M) + 1) for t in range(mu + 1))
    _t2cache[key] = s
    return s


class MM2(MM):
    def __init__(self, m, M, tmax):
        super().__init__(m, M, tmax)
        S2 = [0]
        for t in range(tmax + 1):
            S2.append(S2[-1] + t * t * (min(t, M) + 1))
        self.S2 = S2


def mca_Amin(k, mm, mu, B):
    """Least A (with m*A > k*mu) such that some height works within budget B."""
    m, M = mm.m, mm.M
    R, RT, S0, S1 = mm.sums(mu)
    S2 = mm.S2[mu + 1]
    R0 = n * R; R1 = n * RT

    def ok(A):
        if m * A <= k * mu:
            return None
        C0 = m * A * S0 - k * S1
        C1 = m * A * S1 - k * S2
        d0 = C0 - R0
        if d0 <= 0:
            return None
        d1 = C1 - R1
        h = mu if d1 < (mu + 1) * d0 else d1 // d0
        while (h + 1) * d0 - d1 <= 0:
            h += 1
        th = Fr(n - k, A - k)
        ch = sq_charge(n, k, mu, M, h, th)
        return (h, ch) if ch <= B else None

    lo = list_Amin(k, mm, mu)
    hi = lo
    # exponential search for a feasible hi
    step = max(1, lo // 100000)
    while ok(hi) is None:
        hi += step
        step *= 2
        if hi > n:
            return None
    lo2 = lo
    while lo2 < hi:
        mid = (lo2 + hi) // 2
        if ok(mid) is not None:
            hi = mid
        else:
            lo2 = mid + 1
    r = ok(lo2)
    return lo2, r


def best_mca(k, B, m, Mwin=None, muwin=None):
    R = k / n
    a = a1(R)
    b = beta1(R, a)
    M0 = max(1, round(b * m))
    mu0 = int(m * a / R)
    best = None
    Mw = Mwin or max(3, m // 25)
    muw = muwin or max(5, m // 12)
    tmax = mu0 + muw + 2
    for M in range(max(1, M0 - Mw), M0 + Mw + 1):
        mm = MM2(m, M, tmax)
        for mu in range(max(M, mu0 - muw), tmax - 1, max(1, muw // 15)):
            res = mca_Amin(k, mm, mu, B)
            if res is None:
                continue
            A, (h, ch) = res
            if best is None or A < best[0]:
                best = (A, m, M, mu, h, ch)
    return best


def verify_mca(k, A, m, M, mu, h, B):
    s = rowSlots(n, m, M, mu, h) < columnSlots(k, A, m, M, mu, h)
    ch = sq_charge(n, k, mu, M, h, Fr(n - k, A - k))
    return s, ch <= B, ch


if __name__ == "__main__":
    if len(sys.argv) > 2:
        sys.exit("usage: fo_opt.py [limit]")
    mode = sys.argv[1] if len(sys.argv) > 1 else "limit"
    if mode != "limit":
        sys.exit(f"unknown mode {mode!r}: expected limit")
    if mode == "limit":
        # convergence of the unconstrained first-order list threshold to a_1(R)
        for (den, k) in RATES:
            R = 1 / den
            print(f"rate 1/{den}: continuum radius 1-a1 = {1 - a1(R):.6f} -> {(1 - a1(R)) * n:.1f} errors")
            for m in [100, 200, 400, 800, 1600]:
                bst = best_list(k, None, m)
                A = bst[0]
                print(f"   m={m}: A={A} radius={(n - A) / n:.6f} M={bst[2]} mu={bst[3]} C={bst[4]}")
            sys.stdout.flush()
