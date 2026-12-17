#!/usr/bin/env python3
"""Lane 30 scan: what the index-capped monomial region (step 1b) adds to the pinned
MCA charge of lane 27 (step 1c) on the CubicParentMca support profiles.

Lane 27 charges every regular stage of order r and jet degree t at height H by
    D27(r, t) * Rc^(r+1),  D27(r, t) = H u^(r+1) + (r+1) t a u^r,  a = max(1, 2H),
    u = max(1, 2(t-1)),
the bidegree hypersurface degree in the (a, u) embedding.  Here the order-2 stages are
instead embedded by the index-capped region
    S(a, u, 2g) = {Z^c Y0^b0 Y1^b1 Y2^b2 : c <= a, b0+b1+b2 <= u, b1+2 b2 <= 2g},
g = w - 1 for a stage of index (b1 + 2 b2) at most w.  The cut with l Taylor coefficients
has Z-degree <= l a, jet degree <= l u and index <= l (2(w-2)+1) <= 2 l g, so it lies in
l * S (integer decomposition needs 2g <= u).  A stage with bounds (H, t, w') (w' = w rounded
up to even) has affine degree at most 6 * c3 with
    c3 = H V(u, 2g) + a (t V_B(u, 2g) + w' V_C(u, 2g)),   V(B, C) = C^2 (2B - C) / 8,
the cubic coefficient of the exact lattice-count difference.  Orders 0 and 1 keep D27.

Arithmetic only (exact fractions); an analysis tool for choosing constants, not evidence for
any bound.
"""
import sys
from fractions import Fraction as Q
sys.path.insert(0, "scripts/probes")
import probe_cubic_parent_mca as C
from probe_positive_jet_mca import N, BUDGET
from s16_l27_pinned_mca_scan import ranks_of, height


def unit(t):
    return max(1, 2 * (t - 1))


def D27(r, t, H):
    return H * unit(t) ** (r + 1) + (r + 1) * t * max(1, 2 * H) * unit(t) ** r


def region_degree(H, t, w):
    """6 * c3 for the order-2 stage (H, t, w) in the region embedding, or None."""
    a, u = max(1, 2 * H), unit(t)
    g = max(1, w - 1)
    G = 2 * g
    if G > u:
        return None
    we = w + (w % 2)
    num = (H * G * G * (2 * u - G) * 1 + a * (2 * t * G * G + we * G * (4 * u - 3 * G)))
    # 6 * c3 = 6/8 * num
    return Q(3 * num, 4)


def index_caps(fs, top):
    W = max(f + 2 * b for b, f in enumerate(fs))
    exact = [max(fs[b] + 2 * b for b in range(i, len(fs))) - 2 * i for i in range(top)]
    return W, exact


def cost(k, A, H, caps, fs, mode):
    Rc = -(-k * N // A)
    e = len(caps) - 1
    v = caps[0]
    W, ex = index_caps(fs, e)
    top = 0
    for b in range(e):
        t = caps[b] - b
        if mode == "l27":
            top += D27(2, t, H) * Rc ** 3
        else:
            w = W if mode == "flat" else ex[b]
            d = region_degree(H, t, w)
            top += (min(d, D27(2, t, H)) if d is not None else D27(2, t, H)) * Rc ** 3
    low = sum(D27(0, t, H) * Rc + D27(1, t, H) * Rc ** 2 for t in range(v + 1))
    return H + top + low


def ok(k, m, A, caps, ranks, rate, fs, mode):
    H = height(rate, A, m, fs, caps, ranks)
    if H is None:
        return None
    if not all((k - 1) * c <= m * A for c in caps):
        return None
    if ((N - k) // max(1, 2 * H) + 2) * A > k * N:
        return None
    if cost(k, A, H, caps, fs, mode) > BUDGET:
        return None
    return H


def main():
    for d in C.PROFILES:
        rate, m, fs, cs = d["rate"], d["m"], d["fs"], d["cs"]
        k = N // rate
        ranks = ranks_of(d)
        for mode in ["l27", "flat", "exact"]:
            lo, hi = k, d["A"]
            assert ok(k, m, hi, cs, ranks, rate, fs, mode) is not None
            while hi - lo > 1:
                mid = (lo + hi) // 2
                if ok(k, m, mid, cs, ranks, rate, fs, mode) is not None:
                    hi = mid
                else:
                    lo = mid
            H = ok(k, m, hi, cs, ranks, rate, fs, mode)
            # where does interpolation alone stop?
            print(f"rate 1/{rate} mode={mode}: A={hi} H={H} safe={N - hi} "
                  f"cost/budget={float(Q(cost(k, hi, H, cs, fs, mode), BUDGET)):.6f}")
        # pure interpolation boundary
        lo, hi = k, d["A"]
        while hi - lo > 1:
            mid = (lo + hi) // 2
            if height(rate, mid, m, fs, cs, ranks) is not None:
                hi = mid
            else:
                lo = mid
        print(f"rate 1/{rate}: interpolation alone feasible down to A={hi} (safe {N - hi})")
        W, ex = index_caps(fs, len(cs) - 1)
        print(f"  W={W} stage index caps={ex}")


if __name__ == "__main__":
    main()
