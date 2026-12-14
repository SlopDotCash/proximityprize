"""Exact-integer replicas of the Lean arithmetic used by the in-tree hidden-derivative
certificates (reference checkout 622f3c924).  Every function mirrors a named Lean
definition, with natural-number (truncated) subtraction written as tsub().

Sources (paths relative to the reference checkout):
  ArkLib/Research/ProximityGap/Frontier/FineGridFirstOrderSecurity.lean
      cappedTent, rowSlots, columnSlots
  ArkLib/Research/ProximityGap/Frontier/CarbonListTightFirstOrder.lean
      tightStageOneUnit, tightOrderOneUnits, tightOrderZeroUnits, tightCostHolds
  ArkLib/Research/ProximityGap/Frontier/ScaledSquarefreeSafety.lean
      charge  (= finiteLengthMcaEnvelope at scale one, upper bound)
  ArkLib/Data/CodingTheory/ReedSolomon/ListDecodability/FirstOrder/FiniteLengthParameters.lean
      finiteLengthMcaEnvelope
  ArkLib/Research/ProximityGap/Frontier/SecondOrderBlockCounts.lean / SecondOrderOriginBlocks.lean
      countBelow, blockBudget, sourceBudget
  ArkLib/Data/CodingTheory/ReedSolomon/ListDecodability/DirectJetList.lean
      directJetCommonOrderSum, coarse bound
  ArkLib/ToMathlib/Combinatorics/Enumerative/IncidenceProduct.lean
      dimensionSensitiveIncidenceProduct
  ArkLib/Data/CodingTheory/ReedSolomon/MutualCorrelatedAgreement/PowerBatchedSharpRegularAgreement.lean
      regularPowerBatchedAgreementSharpBound
  ArkLib/Research/ProximityGap/Frontier/StratifiedSecondOrderProduction.lean
      stageUnit
"""

if __name__ == "__main__":
    import sys as _sys
    if len(_sys.argv) > 1:
        _sys.exit("usage: hdcore.py")

from fractions import Fraction as Fr
from functools import lru_cache


def tsub(a, b):
    return a - b if a > b else 0


# ---------------------------------------------------------------- first order
def cappedTent(L, w):
    if 2 * w <= L + 1:
        return w * tsub(L + 1, w)
    return (L + 1) ** 2 // 4


def rowSlots(n, m, M, mu, h):
    s = 0
    for t in range(mu + 1):
        s += n * cappedTent(tsub(m, tsub(t, M)), min(t, M) + 1) * tsub(h + 1, t)
    return s


def columnSlots(k, A, m, M, mu, h):
    s = 0
    for t in range(mu + 1):
        s += (min(t, M) + 1) * (tsub(m * A, k * t) * tsub(h + 1, t))
    return s


def slot_moments(n, k, A, m, M, mu):
    """Return (C0, C1, R0, R1): sum_t c_t, sum_t t c_t, sum_t r_t, sum_t t r_t with
    c_t = (min(t,M)+1)(mA-kt)_+ and r_t = n * cappedTent(...).  For h >= mu the
    slot inequality rowSlots < columnSlots reads (h+1)(C0-R0) > C1-R1."""
    C0 = C1 = R0 = R1 = 0
    for t in range(mu + 1):
        c = (min(t, M) + 1) * tsub(m * A, k * t)
        r = n * cappedTent(tsub(m, tsub(t, M)), min(t, M) + 1)
        C0 += c; C1 += t * c; R0 += r; R1 += t * r
    return C0, C1, R0, R1


def min_height(n, k, A, m, M, mu):
    """Least h >= mu with rowSlots(n,m,M,mu,h) < columnSlots(k,A,m,M,mu,h), or None."""
    C0, C1, R0, R1 = slot_moments(n, k, A, m, M, mu)
    d0 = C0 - R0
    d1 = C1 - R1
    if d0 <= 0:
        return None
    # need (h+1) d0 - d1 > 0  <=>  h+1 > d1/d0
    h = max(mu, d1 // d0)  # (h+1) > d1/d0 when h+1 >= floor(d1/d0)+1
    while (h + 1) * d0 - d1 <= 0:
        h += 1
    # verify with the literal sums for safety
    assert rowSlots(n, m, M, mu, h) < columnSlots(k, A, m, M, mu, h)
    return h


def tightStageOneUnit(k, j, r):
    if j <= 1:
        return 1
    return (j - r) * min(2 * k * (j - 1), k * (2 * r - 1)) + r * (2 * k * (j - 1))


def tightOrderOneUnits(k, mu, M):
    s = 0
    while mu > 0 and M > 0:
        s += tightStageOneUnit(k, mu, min(M, mu))
        mu -= 1; M -= 1
    return s


def tightOrderZeroUnits(mu, M):
    # recursion: (mu+1, M+1) -> (mu, M); (mu+1, 0) -> (mu+1) + (mu, 0)
    while mu > 0 and M > 0:
        mu -= 1; M -= 1
    return mu * (mu + 1) // 2


def tight_cost_C(N, k, A, mu, M):
    """Least integer C with tightCostHolds N k A mu M C."""
    Z = tightOrderZeroUnits(mu, M)
    U = tightOrderOneUnits(k, mu, M)
    num = Z * (A - k) + U * (N - k)
    den = N * (A - k)
    return -(-num // den)


# ---------------------------------------------------------------- first-order MCA charges
def sq_charge(N, k, v, M, h, theta):
    """ScaledSquarefreeSafety.charge (theta a Fraction)."""
    f = v * (2 * M + 1)
    g = h * (2 * M + 1)
    return (Fr(tsub(2 * f, 1) * g) + theta * (g + f + 4 * k * f * g) + N * f
            + (48 * k * k * h + 16 * k) * theta ** 2 * v * M + 8 * k * N * theta * v * M)


def finiteLengthMcaEnvelope(lam, n, D, B, M, H):
    b = B * (2 * M + 1)
    h = H * (2 * M + 1)
    return (Fr(tsub(2 * b, 1) * h) + lam * (h + b + 4 * D * b * h) + tsub(tsub(n, D), 1) * b
            + (48 * D * D * H + 16 * D) * lam ** 2 * B * M
            + 8 * D * tsub(tsub(n, D), 1) * lam * B * M)


def agreementIncidenceRatio(n, D, A):
    return Fr(tsub(n, D), tsub(A, D))


def stageStaircase(mu, M):
    return Fr(tsub(mu, M) * M * (M + 1)) + Fr(M * (M + 1) * (2 * M + 1), 6)


def hybrid_K(mu, M, h, Theta, rho, T):
    """FineGridFirstOrderSecurity.security_of_slots constant (count <= K n^2)."""
    return (Fr(tsub(2 * mu, 1)) * h + Theta * (h + mu) + (4 * Theta * rho * mu * h + mu + 8 * rho * Theta ** 2 * T)
            + (24 * rho ** 2 * h * Theta ** 2 * T + 4 * rho * Theta * T))


# ---------------------------------------------------------------- order two blocks
def unrestricted(l):
    return (l - l // 2) * (l // 2 + 1)


def triangle(l):
    return l * tsub(l, 1) // 2


def countBelow(t, l):
    nn = min(l, 2 * t + 1)
    return tsub(unrestricted(nn), triangle(tsub(nn, t)))


def countBelow_brute(t, l):
    return sum(1 for u in range(t + 1) for b in range(t + 1 - u) if u + 2 * b < l)


def blockBudget2(m, W, v):
    s = 0
    for t in range(v + 1):
        cW1 = countBelow(t, W + 1)
        for z in range(W + m):
            rows = tsub(countBelow(t, tsub(W + m, z + t)), countBelow(t, tsub(W, z + t)))
            cols = tsub(cW1, countBelow(t, tsub(W, z)))
            s += min(rows, cols)
    return s


def sourceBudget2(D, L, W, v):
    return sum(countBelow(t, W + 1) * tsub(L, D * t) for t in range(v + 1))


# ---------------------------------------------------------------- general order d (new, unformalised for d >= 3)
@lru_cache(maxsize=None)
def weighted_count_table(d, t):
    """Return list cnt[s] = #{x in N^d : sum x <= t, sum_i i*x_i = s}, s = 0..d*t."""
    # dp over coordinates i = 1..d; track (total, weight)
    # dp[c][s] = number with sum c and weight s
    from collections import defaultdict
    dp = {(0, 0): 1}
    for i in range(1, d + 1):
        nd = defaultdict(int)
        for (c, s), val in dp.items():
            x = 0
            while c + x <= t:
                nd[(c + x, s + i * x)] += val
                x += 1
        dp = nd
    cnt = [0] * (d * t + 1)
    for (c, s), val in dp.items():
        cnt[s] += val
    return cnt


@lru_cache(maxsize=None)
def prefix_table(d, t):
    cnt = weighted_count_table(d, t)
    pre = [0]
    for c in cnt:
        pre.append(pre[-1] + c)
    return pre  # pre[L] = #{weight < L}


def Cd(d, t, L):
    """#{x in N^d : sum x <= t, sum i x_i < L}."""
    if L <= 0:
        return 0
    pre = prefix_table(d, t)
    if L >= len(pre):
        return pre[-1]
    return pre[L]


def blockBudget_d(d, m, W, v):
    """Order-d analogue of SecondOrderOriginBlocks.blockBudget (relaxed rows as in d = 2)."""
    s = 0
    for t in range(v + 1):
        cW1 = Cd(d, t, W + 1)
        for z in range(W + m):
            rows = tsub(Cd(d, t, W + m - (z + t)), Cd(d, t, W - (z + t)))
            cols = tsub(cW1, Cd(d, t, W - z))
            s += min(rows, cols)
    return s


def sourceBudget_d(d, D, L, W, v):
    return sum(Cd(d, t, W + 1) * tsub(L, D * t) for t in range(v + 1))


# ---------------------------------------------------------------- list charges at order d
def dsip(n, A, k, b, d):
    """dimensionSensitiveIncidenceProduct n A k b d."""
    p = Fr(1)
    for t in range(d):
        p *= Fr((n - k + t + 1) * b, A - k + t + 1)
    return p


def directJetCommonOrderSum(n, A, k, K, B, d):
    P = dsip(n, A, k, 1, d)
    return sum(P * j * (1 + 2 * K * tsub(j, 1)) ** d for j in range(B + 1))


def directJetCoarse(n, A, k, K, B, d):
    return Fr(B) ** 2 * Fr(n * (1 + 2 * K * tsub(B, 1)), A - k + 1) ** d


# ---------------------------------------------------------------- order-r stage bounds (MCA)
def cutJet(K, v, tau):
    return 1 + tau * tsub(v, 1)


def cutChal(l, K, h, tau):
    return l + tau * h


def initialMixed(r, l, K, v, h, tau):
    return h * cutJet(K, v, tau) ** (r + 1) + (r + 1) * v * cutChal(l, K, h, tau) * cutJet(K, v, tau) ** r


def sharpBound(r, n, l, K, k, L, A, v, h, tau=None):
    if tau is None:
        tau = 2 * K
    return (Fr(initialMixed(r, l, K, v, h, tau)) * Fr(n - L + 1, A - L + 1) * dsip(n, A, k, 1, r)
            + Fr(l * tsub(n, L)) * v * Fr(cutJet(K, v, tau)) ** r * dsip(n, L, k, 1, r))


def stageUnit(r, n, k, L, A, H):
    tau = 2 * k
    b = 1 + tau * H
    return (Fr(H * tau ** (r + 1) + (r + 1) * b * tau ** r) * Fr(n - L + 1, A - L + 1) * dsip(n, A, k, 1, r)
            + Fr(tsub(n, L) * tau ** r) * dsip(n, L, k, 1, r))


if __name__ == "__main__":
    # self-tests against the brute force
    for t in range(0, 9):
        for l in range(0, 20):
            assert countBelow(t, l) == countBelow_brute(t, l), (t, l)
            assert Cd(2, t, l) == countBelow(t, l), (t, l)
    print("countBelow and Cd(2) agree with brute force")
