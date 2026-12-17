#!/usr/bin/env python3
"""Lane 30: what step 1d (one cubic stage, later top stages on the two-equation cut) would give
on the existing Lean interpolation profiles.

Charge (analysis of section 4 of sponsor-mca-interpolation-progress.md in lane 27/30 units):
the first top stage pays charge(cap_0, H, idx_0) Rc^3 as in `pcostShaped`; every later top
stage z >= 1 lies on V(F, dF) whose degree in the same region embedding is at most
1 * charge(cap_0, H, idx_0) (`sum_affineDegree_twoCut_region_le` with a degree-1 lift of dF), and
pays that degree times Rc^2. Orders 0 and 1 are unchanged. Arithmetic only.
"""
import sys
sys.path.insert(0, "scripts/probes")
import probe_cubic_parent_mca as CP
from probe_cubic_parent_mca import checked_ranks
from probe_shaped_cubic_mca import checked_profiles
from probe_positive_jet_mca import N, BUDGET
from s16_l27_pinned_mca_scan import height
from s16_l30_region_shifted_scan import D, charge, widx, interp

CURRENT = [335959853, 578055009, 740685068, 849320828]


def cost(d, k, A, H):
    caps = d["cs"]
    Rc = -(-k * N // A)
    e = len(caps) - 1
    d0 = charge(caps[0], H, widx(d, 0, "exact"))
    top = d0 * Rc ** 3 + (e - 1) * d0 * Rc ** 2
    low = sum(D(0, t, H) * Rc + D(1, t, H) * Rc ** 2 for t in range(caps[0] + 1))
    return H + top + low


def ok(d, ranks, A):
    rate, m, fs, caps = d["rate"], d["m"], d["fs"], d["cs"]
    k = N // rate
    if not all((k - 1) * c <= m * A for c in caps):
        return None
    H = height(rate, A, m, fs, caps, ranks)
    if H is None:
        return None
    if ((N - k) // max(1, 2 * H) + 2) * A > k * N:
        return None
    if cost(d, k, A, H) > BUDGET:
        return None
    return H


def main():
    sets = [("cubic-parent", list(CP.PROFILES)), ("shaped", list(checked_profiles()))]
    for name, profs in sets:
        for i, d in enumerate(profs):
            ranks, _, _ = checked_ranks(d)
            k = N // d["rate"]
            lo, hi = k, d["A"]
            while hi - lo > 1:
                mid = (lo + hi) // 2
                if ok(d, ranks, mid) is not None:
                    hi = mid
                else:
                    lo = mid
            ia = interp(d, ranks)
            print(f"{name} 1/{d['rate']}: one-cubic A={hi} H={ok(d, ranks, hi)} safe={N - hi} "
                  f"vs_current={N - hi - CURRENT[i]} interpolation_alone_safe={N - ia}",
                  flush=True)


if __name__ == "__main__":
    main()
