"""Order-d partition-support certificates (d = 2 formalised; d >= 3 uses the same block
encoding, which is NOT formalised in Lean for d >= 3) at n = 2^30.

Per-site origin rank bound (SecondOrderOriginBlocks.blockBudget, generalised):
   r0 = sum_{t<=v} sum_{z<W+m} min(Cd(t, W+m-(z+t)) - Cd(t, W-(z+t)), Cd(t, W+1) - Cd(t, W-z))
Source count lower bound (sourceBudget):  N = sum_{t<=v} Cd(t, W+1) * (m*A - D*t)_+
Certificate (PartitionOriginCertificate.certificate_of_origin_rank): n*r0 < N, v = floor((mA-1)/D).
List bound (upstream DirectJetList): common-order sum  sum_{j<=v} P_d(n,A,k) j (1+2k(j-1))^d
   or the coarse bound v^2 (n(1+2k(v-1))/(A-k+1))^d (the one used by SecondOrderAllWidthLists).
MCA bound (StratifiedSecondOrderProduction.exact_of_degree_charges, any d):
   H + C * sum_{t=1}^v t^(d+1),  C >= max_{r<=d} stageUnit(r,n,k,L,A,H),  H >= n r0 v/(N - n r0).
"""

if __name__ == "__main__":
    import sys as _sys
    if len(_sys.argv) > 1:
        _sys.exit("usage: so_opt.py")

import sys
import numpy as np
from fractions import Fraction as Fr
from hdcore import dsip, stageUnit, tsub

n = 2 ** 30


def weight_prefix(d, t):
    """pre[L] = #{x in N^d: sum x <= t, sum i x_i < L} for L = 0..d*t+1 (numpy int64/object)."""
    # dp[c][s]
    maxs = d * t
    dp = np.zeros((t + 1, maxs + 1), dtype=np.int64)
    dp[0, 0] = 1
    for i in range(1, d + 1):
        nd = np.zeros_like(dp)
        for x in range(0, t + 1):
            sh = i * x
            if sh > maxs:
                break
            nd[x:, sh:] += dp[:t + 1 - x, :maxs + 1 - sh]
        dp = nd
    cnt = dp.sum(axis=0)
    pre = np.concatenate([[0], np.cumsum(cnt)])
    return pre


class Blocks:
    """Per-t block rank contributions blk[t] and column counts cnt[t] for fixed (d, m, W)."""

    def __init__(self, d, m, W, tmax):
        self.d, self.m, self.W = d, m, W
        blk = []
        cnt = []
        z = np.arange(W + m, dtype=np.int64)
        for t in range(tmax + 1):
            pre = weight_prefix(d, t) if d != 2 else None
            if d == 2:
                def C(L):
                    L = np.clip(L, 0, None)
                    nn = np.minimum(L, 2 * t + 1)
                    un = (nn - nn // 2) * (nn // 2 + 1)
                    q = np.clip(nn - t, 0, None)
                    tri = q * np.clip(q - 1, 0, None) // 2
                    return np.clip(un - tri, 0, None)
            else:
                top = len(pre) - 1

                def C(L, pre=pre, top=top):
                    L = np.clip(L, 0, top)
                    return pre[L]
            rows = np.clip(C(W + m - (z + t)) - C(W - (z + t)), 0, None)
            cW1 = C(np.array([W + 1]))[0]
            cols = np.clip(cW1 - C(W - z), 0, None)
            blk.append(int(np.minimum(rows, cols).sum()))
            cnt.append(int(cW1))
        self.blk = blk
        self.cnt = cnt
        # prefix sums
        self.BLK = np.cumsum(np.array(blk, dtype=object))
        self.CNT = np.cumsum(np.array(cnt, dtype=object))
        self.CNT1 = np.cumsum(np.array([t * c for t, c in enumerate(cnt)], dtype=object))

    def surplus(self, D, A, v):
        """(n*r0, N) at agreement A with jet cap v (requires D*v < m*A)."""
        r0 = self.BLK[v]
        N = self.m * A * self.CNT[v] - D * self.CNT1[v]
        return n * r0, N, r0


def list_Amin(blocks, D, Amax_v):
    """Least A such that the certificate surplus holds with v = floor((mA-1)/D)."""
    m = blocks.m
    best = None
    for v in range(0, Amax_v + 1):
        lowA = -(-(D * v + 1) // m)          # ceil((Dv+1)/m)
        highA = (D * (v + 1) + 1 + m - 1) // m - 1  # largest A with mA-1 < D(v+1)
        if lowA > highA:
            continue
        r0 = blocks.BLK[v]
        num = n * r0 + D * blocks.CNT1[v]
        den = m * blocks.CNT[v]
        Aneed = num // den + 1
        A = max(lowA, Aneed)
        if A <= highA:
            if best is None or A < best[0]:
                best = (A, v)
    return best


def list_bound_common(A, k, v, d):
    P = dsip(n, A, k, 1, d)
    return sum(P * j * (1 + 2 * k * tsub(j, 1)) ** d for j in range(v + 1))


def list_bound_coarse(A, k, v, d):
    return Fr(v) ** 2 * Fr(n * (1 + 2 * k * tsub(v, 1)), A - k + 1) ** d


def mca_count(A, k, v, d, r0, N, L=None):
    """Stratified MCA count H + C sum t^(d+1), optimising L in [k, A]."""
    nr = n * r0
    if N <= nr:
        return None
    H = nr * v // (N - nr)
    H = max(H, 1)
    S = sum(t ** (d + 1) for t in range(1, v + 1))

    def C_of(L):
        return max(stageUnit(r, n, k, L, A, H) for r in range(d + 1))

    if L is not None:
        C = C_of(L)
        return H + C * S, H, L, C
    # golden-ish search over L (C_of is unimodal in practice)
    lo, hi = k + 1, A
    for _ in range(60):
        if hi - lo < 3:
            break
        m1 = lo + (hi - lo) // 3
        m2 = hi - (hi - lo) // 3
        if C_of(m1) <= C_of(m2):
            hi = m2
        else:
            lo = m1
    bestL = min(range(lo, hi + 1), key=C_of)
    C = C_of(bestL)
    # integer cap as in Lean (stageCap is an integer >= every unit)
    Cint = -(-C.numerator // C.denominator)
    return H + Cint * S, H, bestL, Cint


if __name__ == "__main__":
    pass


class FastBlocks(Blocks):
    """Blocks computed from a shared PrefixTable (any d)."""

    def __init__(self, table, m, W, tmax):
        self.d, self.m, self.W = table.d, m, W
        z = np.arange(W + m, dtype=np.int64)
        blk = []; cnt = []
        for t in range(tmax + 1):
            rows = np.clip(table.C(t, W + m - (z + t)) - table.C(t, W - (z + t)), 0, None)
            cW1 = int(table.C(t, W + 1))
            cols = np.clip(cW1 - table.C(t, W - z), 0, None)
            blk.append(int(np.minimum(rows, cols).sum()))
            cnt.append(cW1)
        self.blk, self.cnt = blk, cnt
        self.BLK = np.cumsum(np.array(blk, dtype=object))
        self.CNT = np.cumsum(np.array(cnt, dtype=object))
        self.CNT1 = np.cumsum(np.array([t * c for t, c in enumerate(cnt)], dtype=object))
