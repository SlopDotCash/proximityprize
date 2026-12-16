"""Exact integer replicas of the order-d hidden-derivative list arithmetic at n = 2^30.

Every function mirrors a Lean definition term for term (natural subtraction is tsub):

  countBelow            SecondOrderBlockCounts.countBelow                     (order 2)
  countBelow3           ThirdOrderOriginBlocks.countBelow3                     (order 3)
  countBelowD(d, t, l)  #{c in N^d : sum c <= t, sum_i i c_i < l}; for d = 2, 3 it equals the
                        two definitions above (checked in selftest)
  blockBudget(d,m,W,v)  ThirdOrderOriginBlocks.blockBudget at order d (the order-d block cover
                        of HigherJetBigrading.nonzero_labels; equal to the Lean definition at d=3)
  sourceBudget(d,...)   ThirdOrderOriginBlocks.sourceBudget at order d
  dsip(A, k, r)         dimensionSensitiveIncidenceProduct (2^30) A k 1 r
  stage(A,k,K,r,j)      directJetStageCharge of a stage of order r and jet weight j
  common(A,k,K,v,d)     directJetCommonOrderSum (2^30) A k K v d
  tiered(A,k,K,v,e,d)   the new tiered bound: sum_{i<e} stage(d, v-i) + common(v, d-1)

Budgets: B_BLS = floor(P_BLS/2^128) (every prime p >= P_BLS), B_246 = 2^118 (p >= 2^246),
B_255 = 2^127 (p >= 2^255).
"""
import sys
from fractions import Fraction as Fr
from functools import lru_cache
import numpy as np

n = 2 ** 30
P_BLS = 52435875175126190479447740508185965837690552500527637822603658699938581184513
B_BLS = P_BLS // 2 ** 128
B_246 = 2 ** 246 // 2 ** 128
B_255 = 2 ** 255 // 2 ** 128
BUDGETS = {"bls": B_BLS, "246": B_246, "255": B_255}


def tsub(a, b):
    return a - b if a > b else 0


# ---------------------------------------------------------------- Lean count definitions
def unrestricted(l):
    return (l - l // 2) * (l // 2 + 1)


def triangle(l):
    return l * tsub(l, 1) // 2


def countBelow(t, l):
    nn = min(l, 2 * t + 1)
    return tsub(unrestricted(nn), triangle(tsub(nn, t)))


def countBelow3(t, l):
    return sum(countBelow(t - c, tsub(l, 3 * c)) for c in range(t + 1))


@lru_cache(maxsize=None)
def _table(d, t):
    """cnt[s] = #{c in N^d : sum c <= t, sum_i i c_i = s} for s = 0..d*t."""
    dp = np.zeros((t + 1, d * t + 1), dtype=object)
    dp[0, 0] = 1
    for i in range(1, d + 1):
        nd = np.zeros_like(dp)
        for x in range(t + 1):
            sh = i * x
            nd[x:, sh:] += dp[:t + 1 - x, :d * t + 1 - sh]
        dp = nd
    cnt = dp.sum(axis=0)
    pre = [0]
    for c in cnt:
        pre.append(pre[-1] + int(c))
    return pre


def countBelowD(d, t, l):
    pre = _table(d, t)
    if l <= 0:
        return 0
    return pre[min(l, len(pre) - 1)]


def blockBudget(d, m, W, v):
    s = 0
    for t in range(v + 1):
        cW1 = countBelowD(d, t, W + 1)
        for z in range(W + m):
            rows = tsub(countBelowD(d, t, tsub(W + m, z + t)), countBelowD(d, t, tsub(W, z + t)))
            cols = tsub(cW1, countBelowD(d, t, tsub(W, z)))
            s += min(rows, cols)
    return s


def sourceBudget(d, D, L, W, v):
    return sum(countBelowD(d, t, W + 1) * tsub(L, D * t) for t in range(v + 1))


# ---------------------------------------------------------------- list charges
def dsip(A, k, r):
    p = Fr(1)
    for t in range(r):
        p *= Fr(n - k + t + 1, A - k + t + 1)
    return p


def stage(A, k, K, r, j):
    return dsip(A, k, r) * j * (1 + 2 * K * tsub(j, 1)) ** r


def common(A, k, K, v, d):
    P = dsip(A, k, d)
    return sum(P * j * (1 + 2 * K * tsub(j, 1)) ** d for j in range(v + 1))


def tiered(A, k, K, v, e, d):
    top = sum(stage(A, k, K, d, tsub(v, i)) for i in range(e))
    return top + common(A, k, K, v, d - 1)


# integer (numerator) forms, for fast exact budget tests: bound <= B  <=>  num <= B * den
def stage_num(K, r, j):
    return j * (1 + 2 * K * tsub(j, 1)) ** r


def common_num(K, v, d):
    return sum(j * (1 + 2 * K * tsub(j, 1)) ** d for j in range(v + 1))


def tiered_fits(A, k, K, v, e, d, B):
    """Exact test tiered(A,k,K,v,e,d) <= B."""
    return tiered(A, k, K, v, e, d) <= B


def common_fits(A, k, K, v, d, B):
    return common(A, k, K, v, d) <= B


# ---------------------------------------------------------------- fast prefix tables (numpy)
class Prefix:
    """pre[t][l] = countBelowD(d, t, l) for l = 0..d*tmax+1 (clipped), int64.

    Built by the recurrence C_j(t, l) = C_{j-1}(t, l) + C_j(t-1, l-j) (split off the
    weight-j exponent; at j = 3 this is ThirdOrderOriginBlocks.countBelow3_succ), starting from
    C_1(t, l) = min(t+1, l).  Validated against the direct table in selftest."""

    def __init__(self, d, tmax):
        self.d, self.tmax = d, tmax
        S = d * tmax + 2
        self.S = S
        ls = np.arange(S + 1, dtype=np.int64)
        prev = np.array([np.minimum(t + 1, ls) for t in range(tmax + 1)], dtype=np.int64)
        for j in range(2, d + 1):
            cur = np.zeros_like(prev)
            for t in range(tmax + 1):
                cur[t] = prev[t]
                if t > 0:
                    cur[t, j:] += cur[t - 1, :S + 1 - j]
            prev = cur
        self.pre = prev

    def C(self, t, L):
        L = np.clip(L, 0, self.S)
        return self.pre[t, L]


def block_rows(P, m, W, vmax):
    """Per-t block contributions blk[t] (so blockBudget = sum_{t<=v} blk[t]) and C(t,W+1)."""
    z = np.arange(W + m, dtype=np.int64)
    blk, cnt = [], []
    for t in range(vmax + 1):
        rows = P.C(t, np.maximum(W + m - (z + t), 0)) - P.C(t, np.maximum(W - (z + t), 0))
        cW1 = int(P.C(t, W + 1))
        cols = cW1 - P.C(t, np.maximum(W - z, 0))
        blk.append(int(np.minimum(np.maximum(rows, 0), np.maximum(cols, 0)).sum()))
        cnt.append(cW1)
    return blk, cnt


def selftest():
    for t in range(10):
        for l in range(0, 40):
            assert countBelowD(2, t, l) == countBelow(t, l)
            assert countBelowD(3, t, l) == countBelow3(t, l)
            assert countBelowD(4, t, l) == sum(countBelowD(3, t - c, tsub(l, 4 * c))
                                                for c in range(t + 1))
    for d in (2, 3, 4):
        P = Prefix(d, 20)
        for t in range(21):
            for l in range(0, 4 * 21 + 5):
                assert int(P.C(t, l)) == countBelowD(d, t, l), (d, t, l)
    # in-tree order-3 block literals (ThirdOrderAllWidthLists.blsBlock0 and block0)
    assert blockBudget(3, 91, 51, 123) == 11486325
    assert blockBudget(3, 93, 52, 126) == 12677501
    blk, cnt = block_rows(Prefix(3, 130), 91, 51, 123)
    assert sum(blk) == 11486325
    assert sourceBudget(3, 2 ** 29 - 1, 91 * 730024147, 51, 123) == 12333347557410909
    print("fo4core selftest: counts, in-tree block and source literals reproduced")


if __name__ == "__main__":
    if len(sys.argv) > 1:
        sys.exit("usage: fo4core.py")
    if not __debug__:
        sys.exit("Run with assertions enabled")
    print("command: python3 fo4core.py")
    selftest()
