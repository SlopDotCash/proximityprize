#!/usr/bin/env python3
"""Lane 27 scan: pinned (shortened Taylor prefix) charge for MCA on the
CubicParentMca support profiles.

Per regular stage of order r and jet degree t, at height H, the pinned count is
    R^(r+1) * (H*b^(r+1) + (r+1)*t*a*b^r),   a = 2H, b = max(1, 2(t-1)),  R = k n / A,
the bidegree hypersurface degree in the (a, b) embedding times the shortened
incidence price per dimension. This scan only does arithmetic; it is an
analysis tool for choosing a target, not evidence for any bound.
"""
import sys
from fractions import Fraction as Q
sys.path.insert(0, "scripts/probes")
import probe_cubic_parent_mca as C
from probe_positive_jet_mca import N, BUDGET


def ranks_of(d):
    rate, A, m, w, L, fs, cs = (d[k] for k in ["rate", "A", "m", "W", "L", "fs", "cs"])
    cuts = {(t, z): b for t, z, b in d["covers"]}
    parents = {(t, z): (h, i, j, k) for t, z, h, i, j, k in d["parents"]}
    ranks = []
    for t in range(cs[0] + 1):
        total = 0
        for z in range(w + m):
            lo, outlo, hi = max(w - z, 0), max(w - z - t, 0), max(w + m - z - t, 0)
            cols = C.source(t, lo, w, fs)
            rows = [(b, e) for e in range(t + 1) for b in range(t - e + 1) if outlo <= b + 2 * e < hi]
            cut = cuts.get((t, z), 0 if len(rows) <= len(cols) else t + 1)
            cover = sum(1 for (b, e) in rows if b >= cut) + sum(1 for (_, a, b) in cols if b < cut)
            bound = cover
            if (t, z) in parents:
                h, i, j, kk = parents[t, z]
                bound = C.check_parent(t, lo, hi, w, fs, h, i, j, kk)[0]
            total += bound
        ranks.append(total)
    return ranks


def height(rate, A, m, fs, caps, ranks):
    k = N // rate
    dim = mom = 0
    for b, f in enumerate(fs):
        for t in range(caps[b] + 1):
            for a in range(max(0, min(t - b, f) + 1)):
                s = m * A - (k - 1) * t + a + 2 * b
                if s <= 0:
                    return None
                dim += s
                mom += t * s
    gap = dim - N * sum(ranks)
    if gap <= 0:
        return None
    loss = mom - N * sum(t * r for t, r in enumerate(ranks))
    H = max(caps[0], loss // gap)
    if (H + 1) * gap - loss <= 0:
        H += 1
    return H


def pinned_stage(r, t, H, R):
    a = 2 * H
    b = max(1, 2 * (t - 1))
    return R ** (r + 1) * (H * b ** (r + 1) + (r + 1) * t * a * b ** r)


def pinned_cost(rate, A, H, caps):
    k = N // rate
    R = Q(k * N, A)
    cost = Q(H)
    v = caps[0]
    for b, cap in enumerate(caps[:-1]):
        t = cap - b
        cost += pinned_stage(2, t, H, R)
    for t in range(1, v + 1):
        cost += max(pinned_stage(0, t, H, R), pinned_stage(1, t, H, R))
    return cost


def main():
    for d in C.PROFILES:
        rate, m, fs, cs = d["rate"], d["m"], d["fs"], d["cs"]
        ranks = ranks_of(d)
        A0 = d["A"]
        H0 = height(rate, A0, m, fs, cs, ranks)
        assert H0 == d["H"], (H0, d["H"])
        c0 = pinned_cost(rate, A0, H0, cs)
        # binary search the least A with a feasible height and pinned cost within budget
        lo, hi = N // rate, A0
        while hi - lo > 1:
            mid = (lo + hi) // 2
            H = height(rate, mid, m, fs, cs, ranks)
            if H is not None and all((N // rate - 1) * c <= m * mid for c in cs) and pinned_cost(rate, mid, H, cs) <= BUDGET:
                hi = mid
            else:
                lo = mid
        H = height(rate, hi, m, fs, cs, ranks)
        print(f"rate 1/{rate}: Lean A={A0} H={H0} pinned/budget at A0={float(c0 / BUDGET):.4g}; "
              f"least pinned A={hi} H={H} safe={N - hi} gain={A0 - hi}")


if __name__ == "__main__":
    main()
