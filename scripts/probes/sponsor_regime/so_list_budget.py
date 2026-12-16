"""Budgeted order-d list optimum at n = 2^30: maximise e = n - A subject to the certificate
surplus and list bound <= B (common-order sum, and separately the coarse bound)."""

import sys as _sys

if len(_sys.argv) < 7 or (__name__ == "__main__" and len(_sys.argv) > 7):
    _sys.exit("usage: so_list_budget.py D DEN LOGB WHICH MLO MHI")
if __name__ == "__main__":
    try:
        _d, _den, _logb, _mlo, _mhi = int(_sys.argv[1]), int(_sys.argv[2]), int(_sys.argv[3]), int(_sys.argv[5]), int(_sys.argv[6])
    except ValueError:
        _sys.exit("usage: so_list_budget.py D DEN LOGB WHICH MLO MHI")
    if _d not in (2, 3, 4) or _den not in (2, 4, 8, 16) or _logb < 0 or _sys.argv[4] not in ("common", "coarse") or not 1 <= _mlo <= _mhi:
        _sys.exit("usage: so_list_budget.py D DEN LOGB WHICH MLO MHI")

import sys, time
from so_opt import *
from prefix_tables import PrefixTable

def best_at_m(T, d, k, m, B, which, Wstart=None):
    D = k - 1
    den = n // k
    a_guess = {2: 0.70, 4: 0.48, 8: 0.33, 16: 0.23}[den]
    vmax = min(T.tmax, int(m * a_guess * den) + 5)
    res = {}
    def evalW(W):
        if W in res: return res[W]
        b = FastBlocks(T, m, W, vmax)
        r = list_Amin(b, D, vmax)
        if r is None:
            res[W] = None; return None
        A, v = r
        bound = list_bound_common(A, k, v, d) if which == 'common' else list_bound_coarse(A, k, v, d)
        res[W] = (A, v, bound)
        return res[W]
    W0 = Wstart or max(1, int(m * {2: 0.44, 3: 0.57, 4: 0.69}[d]))
    for W in [W0 - 2*max(1,m//20), W0, W0 + 2*max(1,m//20)]:
        if W >= 1: evalW(W)
    cand = [w for w in res if res[w]]
    Wb = min(cand, key=lambda w: res[w][0])
    step = max(1, m // 20)
    while step >= 1:
        improved = True
        while improved:
            improved = False
            for W in [Wb - step, Wb + step]:
                if W >= 1:
                    r = evalW(W)
                    if r and r[0] < res[Wb][0]:
                        Wb = W; improved = True
        step //= 2
    A, v, bound = res[Wb]
    return A, v, Wb, bound

d = int(sys.argv[1]); den = int(sys.argv[2]); logB = int(sys.argv[3]); which = sys.argv[4]
mlo, mhi = int(sys.argv[5]), int(sys.argv[6])
k = n // den
B = 2 ** logB
a_guess = {2: 0.70, 4: 0.48, 8: 0.33, 16: 0.23}[den]
T = PrefixTable(d, int(mhi * a_guess * den) + 6)
best = None
t0 = time.time()
# scan m (radius increases with m; bound increases with v ~ m)
lo, hi = mlo, mhi
results = {}
def feasible(m):
    if m in results: return results[m]
    A, v, W, bound = best_at_m(T, d, k, m, B, which)
    results[m] = (bound <= B, A, v, W, bound)
    return results[m]
# binary search for the largest m whose optimum fits
if not feasible(lo)[0]:
    print("lowest m infeasible", lo, feasible(lo)); sys.exit()
while lo < hi:
    mid = (lo + hi + 1) // 2
    if feasible(mid)[0]:
        lo = mid
    else:
        hi = mid - 1
ok, A, v, W, bound = feasible(lo)
bb = (bound.numerator // bound.denominator)
print(f"d={d} rate=1/{den} B=2^{logB} [{which}]: m={lo} W={W} v={v} A={A} e={n-A} radius={(n-A)/n:.6f} bound=2^{bb.bit_length()-1}.. ({bb.bit_length()} bits) [{time.time()-t0:.0f}s]")
# at m=lo+1 the optimum's bound exceeds B; report it
if lo + 1 <= mhi:
    ok2, A2, v2, W2, b2 = feasible(lo + 1)
    print(f"   m={lo+1}: e={n-A2} bound bits {(b2.numerator//b2.denominator).bit_length()} fits={ok2}")
