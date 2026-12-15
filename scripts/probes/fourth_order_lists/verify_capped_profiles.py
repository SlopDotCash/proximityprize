"""Exact check of the eight capped/truncated order-three profiles of ThirdOrderCappedLists.

For every profile (k, A, m, W, v, c) this recomputes, with Python integers only:

  r = capBlockBudget m W v c      twice: through fastBelow3/fastCap3 (the kernel route) and
                                   through the direct definitions countBelow3/capBelow3
  N = capSourceBudget (k-1) (mA) W v c   (both routes)
  T = sumTo (fun i => (v-i) (1+2k(v-i-1))^3) c,  S = sumTo (fun j => j (1+2k(j-1))^2) (v+1)
  the surplus 2^30 r < N, the charge tieredSum (2^30) A k k v c 3 <= B (exact Fraction),
  c <= W/3, D v < mA, and the failure at A-1 with the same (m, W, v, c);

and prints the literals in the order used by the Lean file.
Usage: verify_capped_profiles.py
"""

import argparse

if __name__ == "__main__":
    argparse.ArgumentParser(description=__doc__, allow_abbrev=False).parse_args()
import sys
from fractions import Fraction as Fr
from capcore import (n, B_BLS, tsub, fastBelow3, countBelow3, capBelow3, fastCap3, capBlock,
                     capSource, topSum, lowSum, tiered, common3)

PROFILES = {
    "bls": [(2 ** 29, 729417188, 107, 60, 144, 17),
            (2 ** 28, 483214967, 103, 81, 183, 21),
            (2 ** 27, 320392707, 101, 97, 239, 23),
            (2 ** 26, 213786455, 98, 110, 310, 25)],
    "255": [(2 ** 29, 729358583, 110, 62, 147, 17),
            (2 ** 28, 483134296, 104, 82, 186, 22),
            (2 ** 27, 320327810, 102, 98, 242, 24),
            (2 ** 26, 213731097, 100, 112, 315, 26)],
    # every prime p >= 2^246 (budget 2^118): only rate 1/16 beats SecondOrderSponsorLists
    "246": [(2 ** 26, 220292347, 30, 32, 94, 7)],
}
BUD = {"bls": B_BLS, "255": 2 ** 127, "246": 2 ** 118}
OLD = {"bls": [344193129, 590347482, 753001846, 859503325],
       "255": [344244485, 590433498, 753079261, 859567481],
       "246": [852782123]}   # SecondOrderSponsorLists, rate 1/16


def certifies(k, A, m, W, v, c, B, r):
    D = k - 1
    N = capSource(D, m * A, W, v, c)
    return n * r < N and tiered(A, k, k, v, c) <= B, N


def main():
    print("command: python3 verify_capped_profiles.py")
    allok = True
    for key in ("bls", "255", "246"):
        B = BUD[key]
        for idx, (k, A, m, W, v, c) in enumerate(PROFILES[key]):
            D = k - 1
            assert W + m < 216 and v <= 320, "outside the kernel replay range"
            r = capBlock(m, W, v, c)
            r_def = capBlock(m, W, v, c, C3=countBelow3, Cc=capBelow3)
            N = capSource(D, m * A, W, v, c)
            N_def = capSource(D, m * A, W, v, c, Cc=capBelow3)
            T = topSum(k, v, c)
            S = lowSum(k, v)
            tb = tiered(A, k, k, v, c)
            ok = (r == r_def and N == N_def and c <= W // 3 and D * v < m * A and n * r < N
                  and tb <= B and k <= A <= n)
            fail1, N1 = certifies(k, A - 1, m, W, v, c, B, r)
            ok = ok and not fail1
            allok &= ok
            nat = (m * A - 1) // D
            print(f"[{key} rate 1/{n // k}] A={A} errors={n - A} (gain {n - A - OLD[key][idx]:+d}) "
                  f"m={m} W={W} v={v} c={c} natural cap={nat}")
            print(f"    r={r} N={N} N/(n r)={Fr(N, n * r).__float__():.10f} "
                  f"tiered/B={float(tb / B):.5f} common/B={float(common3(A, k, k, v) / B):.3f} "
                  f"A-1 certifies: {fail1} (surplus {n * r < N1}, charge "
                  f"{tiered(A - 1, k, k, v, c) <= B}) OK={ok}")
            print(f"    top T={T}")
            print(f"    low S={S}")
    print("ALL OK" if allok else "FAILURE")
    sys.exit(0 if allok else 1)


if __name__ == "__main__":
    main()
