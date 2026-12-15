#!/usr/bin/env python3
"""Task 4: provable bad-scalar counts of one received pair near capacity, n = 2^30.

(a) Circuit endpoint, lifted [L]: Frontier/PuncturedSmoothMca.failure (reserved, e = n-k-2h+1) and
    SmoothCapacityGap.mca_from_base (unreserved, e = n-k-h): MCA error > B/q as soon as
    B < C(s-1, m+1) (resp. C(s, m+1)) and C(B+1,2) <= q.
(b) Lists [L]: Frontier/SameDomainListMca.from_list: #bad >= (L+1)(q+1)/(q+1+L(k-1)).
(c) KKH subset-sum template: bad scalars = distinct (m+1)-subset sums of mu_s (unreserved, agreement k+h)
    or of mu_s minus a point (reserved, k+2h-1).  Char-0 count = #realisable signed vectors.
    Unconditional modulo p when p > (2s)^(s/4) (AM-GM on the s/2 embeddings).
"""

import argparse

if __name__ == "__main__":
    argparse.ArgumentParser(description=__doc__, allow_abbrev=False).parse_args()
from math import comb, log2
from staircase import count_reserved, count_unreserved, max_class
n = 1 << 30
RATES = [(1, 2), (1, 4), (1, 8), (1, 16)]

def kkh_count(s, j, reserved):
    # signed vectors z in {-1,0,1}^{s/2}: z_i = 1_T(zeta^i) - 1_T(-zeta^i); |supp z| = w, (j-w)/2 full pairs
    half = s // 2
    tot = 0
    if not reserved:
        for w in range(0, min(j, half) + 1):
            if (j - w) % 2: continue
            f = (j - w) // 2
            if f > half - w: continue
            tot += comb(half, w) * 2 ** w
        return tot
    # pair 0 = {1,-1} with 1 excluded: z_0 in {0 (neither), -1 (only -1)}; pair 0 never full
    for w0 in (0, 1):        # w0 = 1 means -1 in T
        for w in range(0, min(j - w0, half - 1) + 1):
            if (j - w0 - w) % 2: continue
            f = (j - w0 - w) // 2
            if f > (half - 1) - w: continue
            tot += comb(half - 1, w) * 2 ** w
    return tot

def lg(x):
    return log2(x) if x > 0 else float('-inf')

print("MCA near-capacity templates, log2 of bad-scalar counts (exact integers in the .out file)")
rows = {}
for (a, b) in RATES:
    k = n * a // b
    print(f"\nrate {a}/{b}")
    print(" s | e_res = n-k-2h+1 | circuits C(s-1,m+1) | list R(s) | KKH reserved | e_unres = n-k-h | C(s,m+1) | U(s) | KKH unres | KKH valid mod p if p > 2^")
    for sl in range(5, 11):
        s = 1 << sl
        if s * a % b: continue
        m = s * a // b
        h = n // s
        if m < 1 or m + 1 > s - 1: continue
        circ_r = comb(s - 1, m + 1); circ_u = comb(s, m + 1)
        R = max_class(count_reserved, s, m + 1)[0]; U = max_class(count_unreserved, s, m + 1)[0]
        kr = kkh_count(s, m + 1, True); ku = kkh_count(s, m + 1, False)
        rows[(a, b, s)] = (circ_r, circ_u, R, U, kr, ku)
        print(f" {s} | {n-k-2*h+1:,} | {lg(circ_r):.2f} | {lg(R):.2f} | {lg(kr):.2f} | {n-k-h:,} | {lg(circ_u):.2f} | {lg(U):.2f} | {lg(ku):.2f} | {(s/4)*log2(2*s):.0f}")

print("\nMCA failure upper bound (plain circuit templates) versus budget; list bound for comparison")
for (a, b) in RATES:
    k = n * a // b
    for bl in [30, 31, 40, 64, 96, 120, 127, 128]:
        B = 1 << bl
        best_m = None; best_l = None
        for sl in range(5, 11):
            s = 1 << sl
            if s * a % b: continue
            m = s * a // b; h = n // s
            if m < 1 or m + 1 > s - 1: continue
            circ_r, circ_u, R, U, kr, ku = rows[(a, b, s)]
            for (e, cnt) in [(n - k - 2 * h + 1, circ_r), (n - k - h, circ_u)]:
                if cnt > B and (best_m is None or e < best_m[0]): best_m = (e, s)
            for (e, cnt) in [(n - k - 2 * h + 1, R), (n - k - h, U)]:
                if cnt > B and (best_l is None or e < best_l[0]): best_l = (e, s)
        print(f" rate {a}/{b} B=2^{bl}: MCA e <= {best_m[0]:,} (s={best_m[1]});  list e <= {best_l[0]:,} (s={best_l[1]});  difference {best_l[0]-best_m[0]:,}")
