"""Order four does not fit the sponsor budgets: exact counts.

Part 1 (budget side).  An order-4 stage of jet weight j costs
    stage(A,k,k,4,j) = P_4(A) j (1+2k(j-1))^4 >= j (1+2k(j-1))^4     (P_4(A) >= 1 for A <= n).
Every profile-level list bound available (directJetCommonOrderSum at order 4, and the tiered
bound with at least one order-4 stage) contains the term stage(A,k,k,4,v) of the top jet weight
v.  We print j0 = least j with j(1+2k(j-1))^4 > B (independent of A), and the least j whose
charge exceeds B at the order-3 floor agreement.

Part 2 (interpolation side).  For v < j0 we bound the best order-4 certificate on the FULL
partition support (no truncation of the jet degree) over ALL m >= 1, W >= 4 and coarse degrees
D >= k-1, using only necessary conditions:
  * WLOG D v < mA <= D(v+1) (otherwise the jet cap is a smaller v);
  * then sourceBudget = mA S0 - D S1 with S0 = sum_{t<=v} C4(t,W+1), S1 = sum_t t C4(t,W+1);
  * D >= mA/(v+1) and D >= k-1 give  N <= min(mA(S0 - S1/(v+1)), mA S0 - (k-1) S1);
  * the certificate needs n r < N with r = blockBudget(4,m,W,v).
So A > A_nec(m,W,v) = max(n r/(m(S0-S1/(v+1))), (n r+(k-1)S1)/(m S0)).
Large m is excluded by r >= sum_t C4(t,W+1)(m-5t)_+ (blocks z in [W, W+m-5t) have all columns),
which forces m < 5 n v/(n-A); we scan m up to that bound for the error counts of interest.

Scope.  Part 2 covers the full partition family only.  Supports truncated by total jet degree do
better (order4_truncated.py: 198,229,260 / 467,597,246 / 669,719,072 / 813,207,488 errors without
a budget; at rate 1/16 this passes the Johnson count), and with a budget an order-4 profile of
small jet degree fits (rate 1/16, B_BLS: 694,901,464 errors).  All of these stay below order
three.
"""
import sys
from fractions import Fraction as Fr
import numpy as np
from fo4core import (n, B_BLS, B_246, B_255, tsub, stage, Prefix, block_rows, countBelowD,
                     blockBudget)

RATES = [2, 4, 8, 16]
ORDER3_FLOOR_A = {  # BLS order-3 floors of ThirdOrderAllWidthLists.blsProfiles (the first
    # order-three floors; ThirdOrderCappedLists is higher), A = n - errors
    2: 730024147, 4: 483949490, 8: 321276329, 16: 214783064}


def j0_all(k, B):
    j = 1
    while j * (1 + 2 * k * (j - 1)) ** 4 <= B:
        j += 1
    return j


def j0_at(A, k, B):
    j = 1
    while stage(A, k, k, 4, j) <= B:
        j += 1
    return j


def best_order4(k, vmax, emin_frac):
    """Least A_nec over v <= vmax, W in [4, 4v], m <= 5 v / emin_frac + 1 (see module doc)."""
    best = None
    P = Prefix(4, vmax)
    mcap = int(5 * vmax / emin_frac) + 2
    for W in range(4, 4 * vmax + 1):
        C = [countBelowD(4, t, W + 1) for t in range(vmax + 1)]
        S0 = np.cumsum(np.array(C, dtype=object))
        S1 = np.cumsum(np.array([t * c for t, c in enumerate(C)], dtype=object))
        for m in range(1, mcap + 1):
            blk, _ = block_rows(P, m, W, vmax)
            R = np.cumsum(np.array(blk, dtype=object))
            for v in range(max(1, -(-W // 4)), vmax + 1):
                if m > int(5 * v / emin_frac) + 2:
                    continue
                r, s0, s1 = int(R[v]), int(S0[v]), int(S1[v])
                a1 = Fr(n * r * (v + 1), m * (s0 * (v + 1) - s1))
                a2 = Fr(n * r + (k - 1) * s1, m * s0)
                A = int(max(a1, a2)) + 1
                if best is None or A < best[0]:
                    best = (A, v, W, m, r, s0, s1)
    return best


if __name__ == "__main__":
    if len(sys.argv) > 1:
        sys.exit("usage: order4_obstruction.py")
    print("command: python3 order4_obstruction.py")
    out = []
    for label, B in [("bls", B_BLS), ("2^118 (p>=2^246)", B_246), ("2^127 (p>=2^255)", B_255)]:
        for den in RATES:
            k = n // den
            ja = j0_all(k, B)
            jf = j0_at(ORDER3_FLOOR_A[den], k, B)
            out.append(f"B={label:18s} rate 1/{den:2d}: order-4 stage charge > B for every A once "
                       f"j >= {ja};  at the BLS order-3 floor agreement once j >= {jf}")
    print("\n".join(out))
    sys.stdout.flush()
    # Part 2: best order-4 certificate with v < j0 (A-independent cap), over all m, W, D.
    print("\nBest order-4 certificate with jet degree v <= j0_all(2^128) - 1, i.e. any budget below 2^128 (necessary conditions):")
    for den in RATES:
        k = n // den
        vmax = j0_all(k, 2 ** 128) - 1
        # errors of interest: at least 0.2 n (all order-3 floors are above 0.32/0.54/0.70/0.79 n)
        best = best_order4(k, vmax, 0.2)
        A, v, W, m, r, S0, S1 = best
        print(f"  rate 1/{den}: v <= {vmax}: least admissible A = {A} -> at most {n - A} errors "
              f"({(n - A) / n:.5f} n)  [v={v}, W={W}, m={m}, r={r}]   "
              f"order-3 BLS floor of ThirdOrderAllWidthLists: {n - ORDER3_FLOOR_A[den]} errors")
        sys.stdout.flush()
