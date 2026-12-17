#!/usr/bin/env python3
"""Lane 26 (swarm 2026-12-16): reshape positive-jet cover profiles for small budgets.

`s16_l26_rebudget_profiles.py` keeps the in-tree cover shapes and moves only the agreement.
That works down to about `2^124.7` but gives below-Johnson radii at `2^120` (M31^8) and
`2^119.3` (BabyBear^8), because the height H is pinned at the degree cap and the cost
`H * c3 * sum j^3` with `j ~ 2k * cap` cannot fall far enough.

Here every shape parameter moves: multiplicity m, weight W, a uniform degree cap v, the
number of first-jet classes (top + 1) with shapes f_b = W - 2b, and the incidence cut. The
cover rank uses the plain row/column minimum per block (no sparse corrections), which is an
upper bound on the corrected cover rank used in Lean, so every profile found here is
conservative for the Lean replay. The charge is the in-tree formula (`charges` and the cost
sum of `probe_positive_jet_covers.evaluate`). Greedy coordinate descent from the in-tree
shape, objective = smallest agreement A meeting the budget.

Exact integer arithmetic. This is a probe; any Lean statement replays its numbers.
"""
import math
import sys
from fractions import Fraction
from probe_positive_jet_mca import below, shaped_count, charges, N

FIELDS = {
    "P_BLS": 52435875175126190479447740508185965837690552500527637822603658699938581184513,
    "M31^8": (2**31 - 1) ** 8,
    "BabyBear^8": (15 * 2**27 + 1) ** 8,
    "p0^8": (3 * 2**30 + 1) ** 8,
}
START = {2: (44, 18, 60, 8), 4: (42, 26, 77, 11), 8: (40, 33, 98, 12), 16: (39, 39, 129, 14)}
# largest error count e with (n - e)^2 > n (k - 1) (the Johnson count)
JOHNSON = {2: 314491699, 4: 536870913, 8: 694116762, 16: 805306370}


def shapes(w, top):
    fs = [w - 2 * b for b in range(top + 1)]
    return fs if all(f >= 0 for f in fs) else None


_rank_cache = {}


def ranks(m, w, fs, cap):
    key = (m, w, tuple(fs), cap)
    if key in _rank_cache:
        return _rank_cache[key]
    out = []
    for t in range(cap + 1):
        r = 0
        for z in range(w + m):
            rows = below(t, max(w + m - z - t, 0)) - below(t, max(w - z - t, 0))
            cols = shaped_count(fs, t, max(w - z, 0), w + 1)
            r += min(rows, cols)
        out.append(r)
    _rank_cache[key] = out
    return out


def cost(rate, A, m, w, fs, cap, rk, cut):
    k = N // rate
    d = k - 1
    if not (k <= cut < A) or d * cap > m * A:
        return None
    dim = moment = 0
    for b, f in enumerate(fs):
        for t in range(cap + 1):
            q = min(t - b, f) + 1 if b <= t else 0
            if q <= 0:
                continue
            base = m * A - d * t + 2 * b
            if base <= 0:
                return None
            group = q * base + q * (q - 1) // 2
            dim += group
            moment += t * group
    gap = dim - N * sum(rk)
    if gap <= 0:
        return None
    loss = moment - N * sum(t * r for t, r in enumerate(rk))
    h = max(cap, loss // gap)
    c3, c2, low = charges(k, A, h, cut)
    total = h + low * sum(t * t for t in range(cap + 1))
    for b in range(len(fs) - 1):
        t = cap - b
        j = 1 + 2 * k * max(t - 1, 0)
        total += c3 * j**3 + c2 * t * j * j
    return total, h


def best_A(rate, m, w, cap, top, budget, lams=(0.45, 0.55, 0.65, 0.75)):
    fs = shapes(w, top)
    if fs is None or top > cap:
        return None
    k = N // rate
    rk = ranks(m, w, fs, cap)
    best = None
    for lam in lams:
        def ok(A):
            c = cost(rate, A, m, w, fs, cap, rk, k + int(lam * (A - k)))
            return c is not None and c[0] <= budget
        lo, hi = k + 1, N
        if not ok(hi):
            continue
        while hi - lo > 1:
            mid = (lo + hi) // 2
            if ok(mid):
                hi = mid
            else:
                lo = mid
        if best is None or hi < best[0]:
            best = (hi, lam)
    return best


def descend(rate, budget, start):
    cur = start
    val = best_A(rate, *cur, budget)
    steps = [(dm, dw, dv, dt) for dm in (-4, -2, -1, 0, 1, 2, 4) for dw in (-2, -1, 0, 1, 2)
             for dv in (-8, -4, -2, -1, 0, 1, 2) for dt in (-1, 0, 1)]
    improved = True
    while improved:
        improved = False
        for dm, dw, dv, dt in steps:
            m, w, v, t = cur
            cand = (m + dm, w + dw, v + dv, t + dt)
            if min(cand) <= 0:
                continue
            r = best_A(rate, *cand, budget)
            if r is not None and (val is None or r[0] < val[0]):
                cur, val, improved = cand, r, True
                print(f"    rate 1/{rate}: (m, W, v, top) = {cur}, safe {N - val[0]}, "
                      f"cut fraction {val[1]}", flush=True)
    return cur, val


def main():
    if "--finalize" in sys.argv:
        budget = FIELDS["BabyBear^8"] // 2**128
        print(f"== finalize at the BabyBear^8 count {budget}", flush=True)
        finalize(budget)
        return
    names = sys.argv[1:] or ["M31^8", "BabyBear^8"]
    for name in names:
        q = FIELDS[name]
        budget = q // 2**128
        print(f"== {name}: budget 2^{math.log2(budget):.3f}", flush=True)
        for rate in (2, 4, 8, 16):
            cur, val = descend(rate, budget, START[rate])
            if val is None:
                print(f"  rate 1/{rate}: none", flush=True)
                continue
            safe = N - val[0]
            print(f"  rate 1/{rate}: best (m, W, v, top) = {cur}, safe {safe}, floor {safe + 1}, "
                  f"Johnson {JOHNSON[rate]}, beyond Johnson by {safe - JOHNSON[rate]}",
                  flush=True)



# ---------------------------------------------------------------------------------------------
# Final profiles for the Lean replay (`_S16L26ReshapedJetCover.lean`), at the BabyBear^8 count
# floor((15*2^27+1)^8 / 2^128), which also covers M31^8 and every larger field. Shapes are the
# descent results for BabyBear^8 above; the incidence cut is refined on a finer grid.
LEAN_SHAPES = {2: (17, 6, 23, 2), 4: (17, 10, 31, 4), 8: (16, 11, 40, 4), 16: (15, 13, 51, 4)}


def finalize(budget):
    rows = []
    for rate, (m, w, v, top) in LEAN_SHAPES.items():
        k = N // rate
        fs = shapes(w, top)
        rk = ranks(m, w, fs, v)
        best = best_A(rate, m, w, v, top, budget, lams=tuple(x / 100 for x in range(30, 91)))
        A, lam = best
        cut = k + int(lam * (A - k))
        # local refinement of the cut
        for c in range(max(k, cut - 3000000), min(A, cut + 3000001), 50000):
            r = cost(rate, A - 1, m, w, fs, v, rk, c)
            while r is not None and r[0] <= budget:
                A, cut = A - 1, c
                r = cost(rate, A - 1, m, w, fs, v, rk, c)
        total, h = cost(rate, A, m, w, fs, v, rk, cut)
        assert total <= budget
        prev = cost(rate, A - 1, m, w, fs, v, rk, cut)
        assert prev is None or prev[0] > budget
        c3, c2, low = charges(k, A, h, cut)
        dim = 0
        d = k - 1
        for b, f in enumerate(fs):
            for t in range(v + 1):
                q = min(t - b, f) + 1 if b <= t else 0
                if q > 0:
                    dim += q * (m * A - d * t + 2 * b) + q * (q - 1) // 2
        rows.append((rate, A, k, m, w, v, h, cut, sum(rk), dim, c3, c2, low, top, N - A))
        print(f"  rate 1/{rate}: safe {N - A}, floor {N - A + 1}, beyond Johnson by "
              f"{N - A - JOHNSON[rate]}; charge {total} <= {budget}", flush=True)
        print(f"    Lean: <{A}, {k}, {m}, {w}, {v}, {h}, {cut}, {sum(rk)}, {dim},\n"
              f"      {c3}, {c2}, {low}>  top {top}", flush=True)
    return rows


if __name__ == "__main__":
    main()
