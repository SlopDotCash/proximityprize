"""Small feasibility facts quoted in the report (exact Fractions)."""

import argparse

if __name__ == "__main__":
    argparse.ArgumentParser(description=__doc__, allow_abbrev=False).parse_args()
from fractions import Fraction as Fr
from hdcore import stageUnit, dsip, tsub
from math import log2
n = 2**30
def common(A, k, v, d):
    P = dsip(n, A, k, 1, d)
    return sum(P * j * (1 + 2*k*tsub(j, 1))**d for j in range(v+1))
# agreement fractions near the order-2/3 thresholds (from the continuum runs)
Afrac = {2: 0.682, 4: 0.455, 8: 0.304, 16: 0.205}
print("max v with order-2 common-order list bound <= 2^64, and order-3 <= 2^96:")
for den in [2,4,8,16]:
    k = n//den; A = int(Afrac[den]*n)
    v2 = max([v for v in range(0, 200) if common(A,k,v,2) <= 2**64] or [0])
    v3 = max([v for v in range(0, 200) if common(A,k,v,3) <= 2**96] or [0])
    print(f"  rate 1/{den}: d=2,B=2^64: v<= {v2};  d=3,B=2^96: v <= {v3}")
print("order-3 MCA: min over L of max_r stageUnit(r) * sum_{t<=v} t^4 at H=1 (log2):")
for den in [2,4,8,16]:
    k = n//den; A = int(Afrac[den]*n)
    best = None
    for f in [i/200 for i in range(1, 200)]:
        L = int(k + f*(A-k))
        C = max(stageUnit(r, n, k, L, A, 1) for r in range(4))
        if best is None or C < best: best = C
    for v in [2, 5, 10]:
        tot = 1 + best*sum(t**4 for t in range(v+1))
        print(f"  rate 1/{den} v={v}: log2 count >= {log2(tot):.1f}")
print("order-2 MCA at B=2^96: min count at v>=2, H=1 (log2):")
for den in [2,4,8,16]:
    k = n//den; A = int(Afrac[den]*n)
    best = min(max(stageUnit(r, n, k, int(k + f*(A-k)), A, 1) for r in range(3)) for f in [i/200 for i in range(1,200)])
    for v in [2, 10, 30]:
        print(f"  rate 1/{den} v={v}: log2 count >= {log2(1+best*sum(t**3 for t in range(v+1))):.1f}")
# window widths
safeL = [338952192, 581959680, 743964672, 850657280]; failL = [528482305, 796917761, 931135489, 1002438657]
safeM = [332922880, 570425344, 734003200, 843055104]
print("list widths", [round((f-s)/n, 5) for s, f in zip(safeL, failL)])
print("mca widths", [round((f-s)/n, 5) for s, f in zip(safeM, failL)])
print("order-4 lists: max v with common-order bound <= 2^127 (agreement near order-4 thresholds):")
Afrac4 = {2: 0.672, 4: 0.445, 8: 0.29, 16: 0.195}
for den in [2,4,8,16]:
    k = n//den; A = int(Afrac4[den]*n)
    v4 = max([v for v in range(0, 60) if common(A,k,v,4) <= 2**127] or [0])
    print(f"  rate 1/{den}: v <= {v4}  (m ~ v/(a*den) ~ {v4/(Afrac4[den]*den):.2f})")
