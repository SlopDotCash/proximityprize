#!/usr/bin/env python3
"""Lane 30: the index-capped region price on lane 27's shifted pinned chain.

Exactly the charge `S16L30RegionChain.pcostRegion` decides in Lean. For each profile set and
rate, the least agreement threshold A with
  * an interpolation height H(A) (lane 27's `height`),
  * (k-1) cap_b <= m A,
  * the escape condition at h0 = H - e,
  * H + pcost <= floor(P_BLS / 2^128), Rc = ceil(k n / A),
      pcost = sum_{z<e} charge(cap_z - z, H - z, W - 2z) Rc^3
              + sum_{t<=v} (D(0,t,H) Rc + D(1,t,H) Rc^2),
      charge(t, h, w) = min(D(2,t,h), R(t,h,w)) when the region applies, else D(2,t,h),
      R(t,h,w) = 6 (h g^2 (b-g) + a g (2 w' b + t g - 3 w' g)), a = max(1,2h), b = unit(t),
      g = max(1, w-1), w' = (w+1)//2; the region applies when 2g <= b and (2g < b or t <= 2w').
`exact` mode instead uses the shaped index max_{b' >= z} (f_b' + 2 b') - 2 z.
Arithmetic only; Lean decides the chosen constants.
"""
import sys
sys.path.insert(0, "scripts/probes")
import probe_cubic_parent_mca as CP
from probe_cubic_parent_mca import checked_ranks
from probe_shaped_cubic_mca import checked_profiles
from probe_positive_jet_mca import N, BUDGET
from s16_l27_pinned_mca_scan import height

LANE27 = [335774564, 577781914, 740334393, 848899590]


def unit(t):
    return max(1, 2 * (t - 1))


def D(r, t, h):
    return h * unit(t) ** (r + 1) + (r + 1) * t * max(1, 2 * h) * unit(t) ** r


def R(t, h, w):
    a, b = max(1, 2 * h), unit(t)
    g = max(1, w - 1)
    wp = (w + 1) // 2
    if not (2 * g <= b and (2 * g < b or t <= 2 * wp)):
        return None
    return 6 * (h * g * g * (b - g) + a * g * max(0, 2 * wp * b + t * g - 3 * wp * g))


def charge(t, h, w):
    r = R(t, h, w)
    d = D(2, t, h)
    return d if r is None else min(d, r)


def widx(d, z, mode):
    fs = d["fs"]
    if mode == "flat":
        return d["W"] - 2 * z
    return max(fs[b] + 2 * b for b in range(z, len(fs))) - 2 * z


def cost(d, k, A, H, mode):
    caps = d["cs"]
    Rc = -(-k * N // A)
    e = len(caps) - 1
    top = sum(charge(caps[z] - z, H - z, widx(d, z, mode)) * Rc ** 3 for z in range(e))
    low = sum(D(0, t, H) * Rc + D(1, t, H) * Rc ** 2 for t in range(caps[0] + 1))
    return H + top + low


def ok(d, ranks, A, mode):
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
    if ((N - k) // max(1, 2 * (H - e)) + 2) * A > k * N:
        return None
    if cost(d, k, A, H, mode) > BUDGET:
        return None
    return H


def least(d, ranks, mode):
    k = N // d["rate"]
    lo, hi = k, d["A"]
    assert ok(d, ranks, hi, mode) is not None
    while hi - lo > 1:
        mid = (lo + hi) // 2
        if ok(d, ranks, mid, mode) is not None:
            hi = mid
        else:
            lo = mid
    assert all(ok(d, ranks, hi - j, mode) is None for j in range(1, 30))
    return hi, ok(d, ranks, hi, mode)


def interp(d, ranks):
    k = N // d["rate"]
    lo, hi = k, d["A"]
    while hi - lo > 1:
        mid = (lo + hi) // 2
        if height(d["rate"], mid, d["m"], d["fs"], d["cs"], ranks) is not None:
            hi = mid
        else:
            lo = mid
    return hi


def main():
    sets = [("cubic-parent", list(CP.PROFILES)), ("shaped", list(checked_profiles()))]
    for name, profs in sets:
        for i, d in enumerate(profs):
            ranks, _, _ = checked_ranks(d)
            k = N // d["rate"]
            for mode in ("flat", "exact"):
                A, H = least(d, ranks, mode)
                Rc = -(-k * N // A)
                e = len(d["cs"]) - 1
                ws = [widx(d, z, mode) for z in range(e)]
                region = [R(d["cs"][z] - z, H - z, ws[z]) is not None for z in range(e)]
                print(f"{name} 1/{d['rate']} {mode}: A={A} H={H} Rc={Rc} safe={N - A} "
                      f"vs_lane27={N - A - LANE27[i]} slack={BUDGET - cost(d, k, A, H, mode)} "
                      f"W={d['W']} top={e} idx={ws} region={region}", flush=True)
            print(f"{name} 1/{d['rate']}: interpolation alone down to A={interp(d, ranks)}",
                  flush=True)


if __name__ == "__main__":
    main()
