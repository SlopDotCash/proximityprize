#!/usr/bin/env python3
"""Lane 27: pinned stage price on the ShapedCubicMca support profiles, with and without the
ShiftedCubicMca height retention (top stage at counter z charged at height H - z).

Exact integers. For each profile set and each rate, the least agreement threshold A with
  * an interpolation height H(A) (same count as `probe_positive_jet_covers.evaluate`),
  * (k-1) cap_b <= m A,
  * the escape condition (n-k) // max(1, 2 h0) + 2 <= k n / A at the smallest charged height
    h0 = H - e (with shift) or H (without),
  * H + pcost <= floor(P_BLS / 2^128), with Rc = ceil(k n / A) and
      pcost = sum_{z<e} D(2, cap_z - z, H - s z) Rc^3 + sum_{t<=v} (D(0,t,H) Rc + D(1,t,H) Rc^2),
      s = 1 with shift, 0 without.
Arithmetic only; Lean decides the chosen constants.
"""
import sys
sys.path.insert(0, "scripts/probes")
import probe_cubic_parent_mca as CP
from probe_cubic_parent_mca import checked_ranks
from probe_shaped_cubic_mca import checked_profiles
from probe_positive_jet_mca import N, BUDGET
from s16_l27_pinned_mca_scan import height

MINE = [335774477, 577781692, 740321721, 848883043]


def unit(t):
    return max(1, 2 * (t - 1))


def D(r, t, h):
    return h * unit(t) ** (r + 1) + (r + 1) * t * max(1, 2 * h) * unit(t) ** r


def cost(k, A, H, caps, shift):
    Rc = -(-k * N // A)
    e = len(caps) - 1
    top = sum(D(2, caps[z] - z, H - shift * z) * Rc ** 3 for z in range(e))
    low = sum(D(0, t, H) * Rc + D(1, t, H) * Rc ** 2 for t in range(caps[0] + 1))
    return H + top + low


def ok(d, ranks, A, shift):
    rate, m, fs, caps = d["rate"], d["m"], d["fs"], d["cs"]
    k = N // rate
    if any(f + 2 * b > d["W"] for b, f in enumerate(fs)):
        return None
    if not all((k - 1) * c <= m * A for c in caps):
        return None
    H = height(rate, A, m, fs, caps, ranks)
    if H is None:
        return None
    e = len(caps) - 1
    h0 = H - shift * e
    if ((N - k) // max(1, 2 * h0) + 2) * A > k * N:
        return None
    if cost(k, A, H, caps, shift) > BUDGET:
        return None
    return H


def least(d, ranks, shift):
    k = N // d["rate"]
    lo, hi = k, d["A"]
    assert ok(d, ranks, hi, shift) is not None
    while hi - lo > 1:
        mid = (lo + hi) // 2
        if ok(d, ranks, mid, shift) is not None:
            hi = mid
        else:
            lo = mid
    assert all(ok(d, ranks, hi - j, shift) is None for j in range(1, 30))
    return hi, ok(d, ranks, hi, shift)


def main():
    sets = [("cubic-parent", list(CP.PROFILES)), ("shaped", list(checked_profiles()))]
    for name, profs in sets:
        for i, d in enumerate(profs):
            ranks, _, _ = checked_ranks(d)
            for shift in (0, 1):
                A, H = least(d, ranks, shift)
                k = N // d["rate"]
                Rc = -(-k * N // A)
                safe = N - A
                print(f"{name} 1/{d['rate']} shift={shift}: A={A} H={H} Rc={Rc} safe={safe} "
                      f"vs_lane27={safe - MINE[i]} slack={BUDGET - cost(k, A, H, d['cs'], shift)} "
                      f"W={d['W']} top={len(d['cs']) - 1}", flush=True)


if __name__ == "__main__":
    main()
