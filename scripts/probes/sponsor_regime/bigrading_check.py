"""Brute-force check of the order-d block sizes used by blockBudget_d.

Rows   : target monomials T^h E^e prod_{j=1}^d Y'_j^{c_j} with contact h + d*e < m,
         jet degree t = e + sum c_j, weight w = h + (d-1) e + sum_j (d-j) c_j
         (HigherJetBigrading.targetWeight, localContactOrder).
Columns: source monomials X^x prod_{j=0}^d Y_j^{b_j} in the partition support
         (sum_j j b_j <= W, x + D t < L), t = sum b_j, weight w = x + sum_j (d-j) b_j
         (HigherJetBigrading.sourceWeight).
Nonzero origin-matrix entries lie in blocks of equal (t, w) (HigherJetBigrading.nonzero_labels).
We check: for every block, actual #rows <= formula rows and actual #cols <= formula cols, and
that the formula block sum equals blockBudget_d.  Also report the exact block-min sum."""

import argparse

if __name__ == "__main__":
    argparse.ArgumentParser(description=__doc__, allow_abbrev=False).parse_args()
import itertools
from hdcore import Cd, tsub, blockBudget_d

def check(d, m, W, v, D, L):
    rows = {}
    # enumerate target monomials with jet degree t <= v and contact < m
    for t in range(v + 1):
        for e in range(t + 1):
            for c in itertools.product(range(t + 1), repeat=d):
                if e + sum(c) != t:
                    continue
                for h in range(m):
                    if h + d * e >= m:
                        break
                    w = h + (d - 1) * e + sum((d - j) * c[j - 1] for j in range(1, d + 1))
                    rows[(t, w)] = rows.get((t, w), 0) + 1
    cols = {}
    for t in range(v + 1):
        for b in itertools.product(range(t + 1), repeat=d + 1):
            if sum(b) != t:
                continue
            jw = sum(j * b[j] for j in range(d + 1))
            if jw > W:
                continue
            for x in range(0, max(0, L - D * t)):
                w = x + sum((d - j) * b[j] for j in range(d + 1))
                cols[(t, w)] = cols.get((t, w), 0) + 1
    # formula blocks indexed by (t, z), w = z - W + d t
    tot_formula = 0
    tot_exact = 0
    for t in range(v + 1):
        for z in range(W + m):
            w = z - W + d * t
            fr = tsub(Cd(d, t, W + m - (z + t)), Cd(d, t, tsub(W, z + t)) if W >= z + t else 0)
            fr = tsub(Cd(d, t, W + m - (z + t)) if W + m >= z + t else 0, Cd(d, t, W - (z + t)) if W >= z + t else 0)
            fc = tsub(Cd(d, t, W + 1), Cd(d, t, W - z) if W >= z else 0)
            ar = rows.get((t, w), 0)
            ac = cols.get((t, w), 0)
            assert ar <= fr, ("rows", d, t, z, ar, fr)
            assert ac <= fc, ("cols", d, t, z, ac, fc)
            tot_formula += min(fr, fc)
            tot_exact += min(ar, ac)
    # every nonzero-capable block (both sides nonempty) must be among the (t,z) blocks
    for key in set(rows) & set(cols):
        t, w = key
        z = w + W - d * t
        assert 0 <= z < W + m, ("block outside index range", key, z)
    assert tot_formula == blockBudget_d(d, m, W, v)
    return tot_formula, tot_exact

for (d, m, W, v, D, L) in [(2, 6, 3, 5, 3, 20), (3, 6, 4, 4, 3, 16), (3, 8, 5, 5, 4, 26), (4, 6, 5, 4, 3, 14), (3, 10, 7, 6, 5, 34)]:
    f, e = check(d, m, W, v, D, L)
    print(f"d={d} m={m} W={W} v={v}: formula block sum {f} >= exact block-min sum {e}  OK")
