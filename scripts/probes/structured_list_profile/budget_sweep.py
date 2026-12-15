#!/usr/bin/env python3
"""Task 2: plain-family first-failure upper bounds for several budgets, n = 2^30.
For each budget B: smallest error count e such that the unreserved family U(s) (e = n-k-h)
or the reserved family R(s) (e = n-k-2h+1) has more than B members (exact class counts)."""

import argparse

if __name__ == "__main__":
    argparse.ArgumentParser(description=__doc__, allow_abbrev=False).parse_args()
from staircase import count_unreserved, count_reserved, max_class, n
from math import comb, log2
RATES = [(1, 2), (1, 4), (1, 8), (1, 16)]
BUD = [30, 31, 40, 64, 96, 128]
TABLE = {  # in-tree upper endpoints (full-prize-review.md): (P1 at B=2^30, P2 at B=2^31)
    (1, 2): (500520279, 502025926), (1, 4): (771728657, 771741384),
    (1, 8): (920811049, 921826181), (1, 16): (989855734, 989855741)}
res = {}
for (a, b) in RATES:
    k = n * a // b
    fams = []
    for sl in range(3, 13):
        s = 1 << sl
        if s * a % b:
            continue
        m = s * a // b
        h = n // s
        if m < 1 or m + 1 > s - 1:
            continue
        U = max_class(count_unreserved, s, m + 1)[0]
        R = max_class(count_reserved, s, m + 1)[0]
        fams.append((n - k - 2 * h + 1, R, f"R({s})"))
        fams.append((n - k - h, U, f"U({s})"))
    for bl in BUD:
        B = 1 << bl
        best = min((e, nm, L) for (e, L, nm) in fams if L > B)
        res[(a, b, bl)] = best
        tab = ""
        if bl == 30:
            tab = f"  table P1 endpoint {TABLE[(a,b)][0]} (gain {best[0]-TABLE[(a,b)][0]})"
        if bl == 31:
            tab = f"  table P2 endpoint {TABLE[(a,b)][1]} (gain {best[0]-TABLE[(a,b)][1]})"
        print(f"rate {a}/{b} B=2^{bl}: e <= {best[0]} via {best[1]} (list {best[2]} ~2^{log2(best[2]):.2f}, excess 2^{log2(best[2])-bl:.2f}){tab}")
