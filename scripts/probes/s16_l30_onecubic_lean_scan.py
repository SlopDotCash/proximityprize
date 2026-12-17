#!/usr/bin/env python3
"""Lane 30: the exact charge `S16L30Region.pcostOne` (_S16L30OneCubicChain) (step 1d, region embedding only) on
triangular profiles with plain row/column covers.

pcostOne = H + D R^3 + (e - 1) D R^2 + sum_{t <= v} (D(0,t,H) R + D(1,t,H) R^2),
D = regionDegree(max(1,2H), unit(v), max(1,W-1), H, v, (W+1)//2), R = ceil(k n / A),
escape ((n-k)//max(1,2H) + 2) A <= k n, region condition 2 max(1,W-1) <= unit(v).
For each profile the least A with an interpolation height (Lean budget) and these conditions.
Arithmetic only; Lean decides the chosen constants.
"""
import sys
sys.path.insert(0, "scripts/probes")
import s16_l30_large_scan as L
import s16_l30_region_shifted_scan as S
from s16_l27_pinned_mca_scan import height
N, BUDGET = L.N, L.BUDGET


def region(t, h, w):
    a, b, g, wp = max(1, 2 * h), S.unit(t), max(1, w - 1), (w + 1) // 2
    assert 2 * g <= b
    return 6 * (h * g * g * (b - g) + a * g * max(0, 2 * wp * b + t * g - 3 * wp * g))


def cost(k, A, H, W, v, e):
    Rc = -(-k * N // A)
    D = region(v, H, W)
    low = sum(S.D(0, t, H) * Rc + S.D(1, t, H) * Rc ** 2 for t in range(v + 1))
    return H + D * Rc ** 3 + max(e - 1, 0) * D * Rc ** 2 + low


def ok(rate, m, W, e, v, rk, A):
    k = N // rate
    fs = [W - 2 * b for b in range(e + 1)]
    if (k - 1) * v > m * A:
        return None
    H = height(rate, A, m, fs, [v] * (e + 1), rk)
    if H is None:
        return None
    if ((N - k) // max(1, 2 * H) + 2) * A > k * N:
        return None
    if cost(k, A, H, W, v, e) > BUDGET:
        return None
    return H


def least(rate, m, W, e, v):
    fs = [W - 2 * b for b in range(e + 1)]
    rk = L.ranks_shape(m, W, fs, v)
    lo, hi = N // rate, N
    if ok(rate, m, W, e, v, rk, hi) is None:
        return None, None
    while hi - lo > 1:
        mid = (lo + hi) // 2
        if ok(rate, m, W, e, v, rk, mid) is not None:
            hi = mid
        else:
            lo = mid
    return hi, ok(rate, m, W, e, v, rk, hi)


if __name__ == "__main__":
    rate = int(sys.argv[1])
    start = tuple(map(int, sys.argv[2:6]))
    L.evaluate = lambda r, m, W, e, v: (None if not (0 <= e <= W // 2 and v > e) else
                                        (lambda x: None if x[0] is None else x)(least(r, m, W, e, v)))
    cur, val = L.descend(rate, start)
    print(f"FINAL pcostOne 1/{rate}: {cur} A={val[0]} H={val[1]} safe={N - val[0]} "
          f"vs_large={N - val[0] - {2: 338165785, 4: 580540356, 8: 742834877, 16: 850690764}[rate]}")
