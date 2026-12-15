#!/usr/bin/env python3
"""Exact integer checks for the P1 half-rate allocation window.

Re-derives every numeral used by P1HalfFourHeadAllocationIff.lean and
P1HalfAllocationDefect.lean (n = 2^30, k = 2^29, e = 268,435,457 + j).
Exits non-zero on any mismatch.
"""

import argparse

if __name__ == "__main__":
    argparse.ArgumentParser(description=__doc__, allow_abbrev=False).parse_args()
import sys

n = 2**30
k = 2**29
h = n // 4
P1 = 2**30 * (2**128 + 192) + 1
J_MAX = 17605042  # last j covered by the kernel-checked four-head cover

def check(cond, msg):
    if not cond:
        print("FAIL:", msg)
        sys.exit(1)
    print("ok  :", msg)

check(h + 1 == 268435457, "first open count is h+1 = 268,435,457")
check(268435457 + J_MAX == 286040499, "window end 286,040,499")
check(n - 268435457 == 805306367, "t = n - e at j=0")
for j in (0, 1, 2, 3, J_MAX):
    e = 268435457 + j
    t = n - e
    T = t - 1
    check(T == 805306366 - j, f"T = t-1 = 805,306,366 - j at j={j}")
    # hole conservation: 3|holes| + 8T + 12 <= 3n + 6k
    hole_room = 3 * n + 6 * k - 12 - 8 * T
    check(hole_room == 4 + 8 * j, f"3|holes| <= 4 + 8j = {hole_room} at j={j}")
    # defect bound: defect + 24T + 27 <= 12n + 12k
    room = 12 * n + 12 * k - 27 - 24 * T
    check(room == 21 + 24 * j, f"defect <= 21 + 24j = {room} at j={j}")
    # the realize conditions: k <= T
    check(k <= T, f"k <= T at j={j}")
check((3 * n + 6 * k - 12 - 8 * 805306366) // 3 == 1, "exactly one hole at j=0")
# T = 805306367 would be infeasible (hole_room < 3): the old floor 268,435,456
check(3 * n + 6 * k - 12 - 8 * 805306367 < 3, "no allocation at e = 268,435,456 (T = 805,306,367)")
# field-size conditions at P1
check(16 * n * n < P1, "16 n^2 < P1 (capacity^2 < |F| since capacity <= 4n)")
check(P1 < 2**128 * (n + 1), "P1 < 2^128 (n+1): n+1 labels exceed the budget")
check(n * 2**128 <= P1, "n * 2^128 <= P1: n labels within the budget")
check(P1 // 2**128 == n, "B = floor(P1 / 2^128) = n")
check(P1 > 6404, "char P1 > 6404")
# ceiling identity used by ceiling_step: ceil((1 - e/n) n) = n - e
for j in (0, 1, J_MAX):
    e = 268435457 + j
    check(n - e == 805306367 - j, f"ceiling n - e at j={j}")
# triple-count criterion: 2 (n - tripleCount) <= 21 + 24 j
for j in (0, 1, 2, J_MAX):
    need = n - (21 + 24 * j) // 2
    print(f"      j={j}: an overrun needs a four-tuple with >= {need} exact 3+1 coordinates"
          f" (n - {n - need})")
# four-fiber stratum at j = 1 (P1HalfFourFiberStratum)
m = h - 1
check(m == 268435455, "fiber size h-1 = 268,435,455")
check(2 * m == k - 2, "f_i - f_j has degree 2(h-1) = k-2")
check(3 * m == 805306366 - 1, "cores 3(h-1) = T at j = 1")
check(n - 4 * m == 4, "four leftover coordinates are the holes")
check(4 * m + 4 * 4 == n + 12, "capacity n + 12")
check((n + 12) ** 2 < P1, "(n+12)^2 < P1")
# holes_identity at j = 1 with four holes: every slack vanishes
T1 = 805306365
check(12 * (k - 2) + 6 * n - 16 * T1 == 6 * 4, "holes_identity leaves zero slack at |holes| = 4, j = 1")
check(4 * T1 - 2 * (n - 4) == n - 4, "N_3 = n - 4 and N_2 = 0 at |holes| = 4")
print("all checks passed")
