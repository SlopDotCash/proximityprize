"""Pure-integer verification of the order-2 list profiles at n = 2^30 for the budget 2^118
(every prime p >= 2^246), and the literals of SecondOrderSponsorLists.lean.

Lean definitions replicated: SecondOrderBlockCounts.countBelow (closed form),
SecondOrderOriginBlocks.blockBudget / sourceBudget, and the restricted kernel sum fastBlock2
(z < W+m-t; the omitted blocks have no rows).  The list charge is the actual-stage common-order
sum directJetCommonOrderSum (2^30) A k k v 2 = P_2(A) * sum_{j<=v} j (1+2k(j-1))^2.
Checks: jet cap, r = blockBudget = fastBlock2, N = sourceBudget, surplus 2^30 r < N,
P_2(A) S <= 2^118 exactly, and that A - 1 has no certificate for the same (m, W).
"""
import sys
from fractions import Fraction as Fr
from fo4core import n, B_246, tsub, countBelow, dsip


def blockBudget2(m, W, v):
    s = 0
    for t in range(v + 1):
        cW1 = countBelow(t, W + 1)
        for z in range(W + m):
            s += min(tsub(countBelow(t, tsub(W + m, z + t)), countBelow(t, tsub(W, z + t))),
                     tsub(cW1, countBelow(t, tsub(W, z))))
    return s


def fastBlock2(m, W, v):
    s = 0
    for t in range(v + 1):
        cW1 = countBelow(t, W + 1)
        for z in range(tsub(W + m, t)):
            s += min(tsub(countBelow(t, tsub(W + m, z + t)), countBelow(t, tsub(W, z + t))),
                     tsub(cW1, countBelow(t, tsub(W, z))))
    return s


def sourceBudget2(D, L, W, v):
    return sum(countBelow(t, W + 1) * tsub(L, D * t) for t in range(v + 1))


def stage2(K, v):
    return sum(j * (1 + 2 * K * tsub(j, 1)) ** 2 for j in range(v + 1))


PROFILES = [(2 ** 29, 733064518, 300, 131), (2 ** 28, 490015177, 256, 161),
            (2 ** 27, 328073910, 240, 183), (2 ** 26, 220959701, 220, 197)]
INTREE = [338952192, 581959680, 743964672, 850657280]  # SecondOrderAllWidthLists floors

if __name__ == "__main__":
    if len(sys.argv) > 1:
        sys.exit("usage: verify_order2_profiles.py")
    if not __debug__:
        sys.exit("Run with assertions enabled")
    print("command: python3 verify_order2_profiles.py")
    for (k, A, m, W), old in zip(PROFILES, INTREE):
        D = k - 1
        v = (m * A - 1) // D
        assert m * A <= D * (v + 1) and D * v < m * A
        r = blockBudget2(m, W, v)
        assert r == fastBlock2(m, W, v)
        N = sourceBudget2(D, m * A, W, v)
        assert n * r < N
        S = stage2(k, v)
        bound = dsip(A, k, 2) * S
        assert bound <= B_246
        v1 = (m * (A - 1) - 1) // D
        cert1 = n * blockBudget2(m, W, v1) < sourceBudget2(D, m * (A - 1), W, v1)
        blocks = sum(tsub(W + m, t) for t in range(v + 1))
        print(f"rate 1/{n // k}: A={A} errors={n - A} (+{n - A - old} over the in-tree order-2 "
              f"floor) m={m} W={W} v={v} r={r} N={N} bound={float(bound):.4e} "
              f"(2^118={float(B_246):.4e}) A-1 certifies: {cert1} blocks={blocks}")
        print(f"    stage={S}")
