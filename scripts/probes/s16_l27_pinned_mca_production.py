#!/usr/bin/env python3
"""Lane 27: integer constants for the pinned MCA production theorem.

For each CubicParentMca profile, find the least agreement threshold A such that
  * the height H(A) of `s16_l27_pinned_mca_scan.height` exists (the interpolation count),
  * (k-1) * cap_b <= m * A for every class cap,
  * the escape condition (n-k) // max(1, 2H) + 2 <= k n / A holds,
  * H + pinned chain cost <= floor(P_BLS / 2^128), where the chain cost uses the
    integer price Rc = ceil(k n / A) and
      sum_{b < e} D(2, cap_b - b) Rc^3 + sum_{t <= v} (D(0,t) Rc + D(1,t) Rc^2),
      D(r, t) = H u^(r+1) + (r+1) t max(1, 2H) u^r,  u = max(1, 2(t-1)).
This is the exact formula of `_S16L27PinnedMcaChain.pcost`. Arithmetic only.
"""
import sys
sys.path.insert(0, "scripts/probes")
import probe_cubic_parent_mca as C
from probe_positive_jet_mca import N, BUDGET
from s16_l27_pinned_mca_scan import ranks_of, height


def unit(t):
    return max(1, 2 * (t - 1))


def D(r, t, H):
    return H * unit(t) ** (r + 1) + (r + 1) * t * max(1, 2 * H) * unit(t) ** r


def cost(k, A, H, caps):
    Rc = -(-k * N // A)
    e = len(caps) - 1
    v = caps[0]
    top = sum(D(2, caps[b] - b, H) * Rc ** 3 for b in range(e))
    low = sum(D(0, t, H) * Rc + D(1, t, H) * Rc ** 2 for t in range(v + 1))
    return H + top + low


def ok(k, m, A, caps, ranks, rate, fs):
    H = height(rate, A, m, fs, caps, ranks)
    if H is None:
        return None
    if not all((k - 1) * c <= m * A for c in caps):
        return None
    if ((N - k) // max(1, 2 * H) + 2) * A > k * N:
        return None
    if cost(k, A, H, caps) > BUDGET:
        return None
    return H


def main():
    for d in C.PROFILES:
        rate, m, fs, cs = d["rate"], d["m"], d["fs"], d["cs"]
        k = N // rate
        ranks = ranks_of(d)
        lo, hi = k, d["A"]
        assert ok(k, m, hi, cs, ranks, rate, fs) is not None
        while hi - lo > 1:
            mid = (lo + hi) // 2
            if ok(k, m, mid, cs, ranks, rate, fs) is not None:
                hi = mid
            else:
                lo = mid
        H = ok(k, m, hi, cs, ranks, rate, fs)
        # monotonicity spot check just below
        below = [ok(k, m, hi - j, cs, ranks, rate, fs) for j in range(1, 50)]
        print(f"rate 1/{rate}: caps={cs} A={hi} H={H} safe={N - hi} cost={cost(k, hi, H, cs)} "
              f"budget={BUDGET} slack={BUDGET - cost(k, hi, H, cs)} "
              f"Rc={-(-k * N // hi)} below_ok={sum(b is not None for b in below)} "
              f"leanA={d['A']} gain={d['A'] - hi}")


if __name__ == "__main__":
    main()
