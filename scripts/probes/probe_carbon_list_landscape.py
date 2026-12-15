#!/usr/bin/env python3
"""Exploratory exact-integer landscape printout for the list-decoding benchmarks
(single-threaded, well under a second).

Scope: this script only prints binomial / packing comparisons to help choose where to look.
It proves nothing, is not referenced by any Lean module or note, and its "safe" labels are
the outputs of the printed formulas, not certified thresholds. The production intervals
hard-coded in `check_production_gaps` are a snapshot taken when the script was written and
are NOT kept in sync with the table in docs/research/proximity-gap/full-prize-review.md,
which is the source of truth (several endpoints there have since moved).
"""
import argparse

if __name__ == "__main__":
    argparse.ArgumentParser(description=__doc__, allow_abbrev=False).parse_args()
import math

def check_base_lengths():
    print("=== 1. BASE LENGTHS (q < 2^256, B_max = 2^128 - 1) ===")
    B_max = (1 << 128) - 1
    configs = [
        ("1/2", 256, 128),
        ("1/4", 256, 64),
        ("1/8", 256, 32),
        ("1/16", 512, 32),
    ]
    for name, h, k in configs:
        print(f"\nRate {name}: h={h}, k={k}")
        # Find smallest t where choose(h, k) // choose(t, k) <= B_max (AgreementSubsetListPacking)
        for t in range(k, h + 1):
            pack = math.comb(h, k) // math.comb(t, k)
            if pack <= B_max:
                print(f"  Packing safe at t={t} (e={h-t}, radius={(h-t)}/{h}): pack={pack:.3e} <= B_max={B_max:.3e}")
                break
        # Check Johnson + Omissions + Hahn at h, k
        t_j = math.isqrt(h * (k - 1)) + 1
        print(f"  Strict Johnson safe at t={t_j} (e={h-t_j}): J_list <= {h}")
        # Check PrescribedProductList: h * B_max < comb(h, k+1)
        print(f"  Product t={k+1} (e={h-(k+1)}): comb({h},{k+1}) / {h} = {math.comb(h, k+1)//h:.3e} vs B_max={B_max:.3e}")
        # What if we fix product in mu_h AND sum S_1? Wait: what about quotient fibers h = M * s?
        for M in [2, 4, 8, 16, 32, 64, 128, 256, 512]:
            if h % M == 0:
                s = h // M
                # ReservedFiberList / TwoAnchorListWitness on h = M * s:
                # k = b * s => if k % s == 0:
                if k % s == 0 and k // s >= 1:
                    b = k // s
                    # 1 reserved fiber: t = b*s + (s-1) = k + s - 1, count = comb(M-1, b)
                    c1 = math.comb(M - 1, b)
                    # 2 reserved fibers with fixed product: t = (b+1)*s + (s-1) = k + 2s - 1, count >= comb(M-2, b+1)/M
                    c2 = math.comb(M - 2, b + 1) // M if M >= b + 3 else 0
                    if c1 > B_max or c2 > B_max:
                        print(f"    M={M}, s={s}, b={b}: 1-res(e={h-(k+s-1)})={c1:.3e}, 2-res-prod(e={h-(k+2*s-1)})={c2:.3e}")

def check_production_gaps():
    print("\n=== 2. PRODUCTION n = 2^30 BENCHMARKS ===")
    n = 1 << 30
    B1 = 1 << 30
    B2 = 1 << 31
    rates = [
        ("1/2", n // 2, 314491700, 500520279, 502025926),
        ("1/4", n // 4, 536870914, 771730931, 771742624),
        ("1/8", n // 8, 694116763, 921278875, 922039409),
        ("1/16", n // 16, 805306371, 989855734, 989855741),
    ]
    for name, k, lo1, hi1, hi2 in rates:
        print(f"Rate {name} (k={k}): P1=[{lo1}, {hi1}] (t in [{n-hi1}, {n-lo1}]), P2=[{lo1 if name!='1/8' else lo1+1}, {hi2}] (t in [{n-hi2}, {n-(lo1 if name!='1/8' else lo1+1)}])")
        # Check quotient sizes M where comb(M, m) / M >= B1, B2
        for exp in range(3, 13):
            M = 1 << exp
            s = n // M
            if k % s != 0:
                continue
            b = k // s # k = b * s
            # Standard quotient locator degree m = b + 1 (fixing c_0 -> M choices):
            # What if we fix c_0 (M choices) AND c_1, ..., c_a? Or use rational/multi-level quotients?
            for m in range(b + 1, min(M, b + 6)):
                tot = math.comb(M, m)
                if tot > B1:
                    t_base = m * s + (s - 1)
                    e_base = n - t_base
                    if e_base <= hi2 + 5 * s:
                        print(f"  M={M} (s={s}), b={b}, m={m}: comb(M,m)={tot:.3e}, comb/M={tot//M:.3e}, e_base={e_base} (vs hi1={hi1})")

if __name__ == "__main__":
    check_base_lengths()
    check_production_gaps()
