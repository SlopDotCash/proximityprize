"""Probe: the row encoding of ThirdOrderOriginBlocks forgets tau >= 0.

A target monomial T^tau E^eps Y1'^c1 Y2'^c2 Y3'^c3 in block (t,z) has contact order
kappa = tau + 3 eps = z + t + (c2 + 2 c3 + 3 eps) - W, so tau >= 0 forces c2 + 2 c3 >= W - z - t,
which is stronger than the slice condition c2 + 2 c3 + 3 eps >= W - z - t used by rowEncoding.
Tight rows: #{(c2,c3,eps): c2+c3+eps <= t, c2+2c3 >= W-z-t, c2+2c3+3eps < W+m-z-t}.
Brute-force check of the tight count against an enumeration of target monomials (tau, eps, c),
then the block budget with tight rows at in-tree profiles.
"""
import itertools, sys
if __name__ == "__main__" and len(sys.argv) > 1:
    sys.exit("usage: tight_rows_probe.py")
if __name__ == "__main__" and not __debug__:
    sys.exit("Run with assertions enabled")
from fo4core import tsub, countBelowD, blockBudget, n

def tight_rows(t, z, m, W):
    lo = W - z - t          # may be negative
    hi = W + m - z - t      # exclusive bound on c2+2c3+3eps
    cnt = 0
    for c3 in range(t + 1):
        for c2 in range(t + 1 - c3):
            s = c2 + 2 * c3
            if s < lo or s >= hi:
                continue
            emax = t - c2 - c3
            # eps with s + 3 eps < hi  ->  eps <= (hi - 1 - s)//3
            cnt += min(emax, (hi - 1 - s) // 3) + 1
    return cnt

def brute_rows(t, z, m, W):
    # target monomials with jet degree t, contact tau + 3 eps < m, in block z:
    # kappa = z + t + c2 + 2 c3 + 3 eps - W
    cnt = 0
    for eps in range(t + 1):
        for c1 in range(t + 1 - eps):
            for c2 in range(t + 1 - eps - c1):
                c3 = t - eps - c1 - c2
                kappa = z + t + c2 + 2 * c3 + 3 * eps - W
                tau = kappa - 3 * eps
                if 0 <= tau and kappa < m:
                    cnt += 1
    return cnt

for (m, W) in [(6, 4), (8, 5), (10, 7), (9, 9)]:
    for t in range(7):
        for z in range(W + m):
            assert tight_rows(t, z, m, W) == brute_rows(t, z, m, W), (m, W, t, z)
print("command: python3 tight_rows_probe.py")
print("tight row count = brute-force enumeration of target monomials (small cases)")

def tight_block(m, W, v):
    s = 0
    for t in range(v + 1):
        cW1 = countBelowD(3, t, W + 1)
        for z in range(W + m):
            rows = tight_rows(t, z, m, W)
            cols = tsub(cW1, countBelowD(3, t, tsub(W, z)))
            s += min(rows, cols)
    return s

for (m, W, v) in [(20, 11, 27), (40, 22, 54)]:
    print(f"m={m} W={W} v={v}: blockBudget={blockBudget(3, m, W, v)} tight={tight_block(m, W, v)}")
    sys.stdout.flush()
