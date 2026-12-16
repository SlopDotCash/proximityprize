"""Order-d stratified MCA optimum (StratifiedSecondOrderProduction.exact_of_degree_charges) at
n = 2^30: count = H + C * sum_{t=1}^v t^(d+1), C >= max_{r<=d} stageUnit(r,n,k,L,A,H),
H >= n r0 v/(N - n r0), certificate n r0 < N.  Float screening, exact verification."""

import sys as _sys

if __name__ == "__main__" and (len(_sys.argv) != 5):
    _sys.exit("usage: so_mca_opt.py D LOGB DENS MLIST")
if __name__ == "__main__":
    try:
        _d, _logb = int(_sys.argv[1]), int(_sys.argv[2])
        _dens = [int(x) for x in _sys.argv[3].split(",")]
        _mlist = [int(x) for x in _sys.argv[4].split(",")]
    except ValueError:
        _sys.exit("usage: so_mca_opt.py D LOGB DENS MLIST")
    if _d < 1 or _logb < 0 or not _dens or any(_den not in (2, 4, 8, 16) for _den in _dens) or len(set(_dens)) != len(_dens) or not _mlist or any(_m < 1 for _m in _mlist) or len(set(_mlist)) != len(_mlist):
        _sys.exit("usage: so_mca_opt.py D LOGB DENS MLIST")

import sys
import numpy as np
from fractions import Fraction as Fr
from so_opt import Blocks, FastBlocks, n
from prefix_tables import PrefixTable
from hdcore import stageUnit, dsip

def dsip_f(n, A, k, r):
    p = 1.0
    for t in range(r):
        p *= (n - k + t + 1) / (A - k + t + 1)
    return p

def stageUnit_f(r, k, L, A, H):
    tau = 2.0 * k
    b = 1 + tau * H
    return ((H * tau ** (r + 1) + (r + 1) * b * tau ** r) * (n - L + 1) / (A - L + 1) * dsip_f(n, A, k, r)
            + (n - L) * tau ** r * dsip_f(n, L, k, r))

def bestC_f(d, k, A, H):
    f = lambda L: max(stageUnit_f(r, k, L, A, H) for r in range(d + 1))
    lo, hi = k + 1.0, float(A)
    for _ in range(100):
        m1 = lo + (hi - lo) / 3; m2 = hi - (hi - lo) / 3
        if f(m1) <= f(m2): hi = m2
        else: lo = m1
    L = int(round((lo + hi) / 2))
    return f(L), L

def count_f(d, k, A, v, r0, N):
    nr = n * r0
    if N <= nr: return None
    H = max(1, (nr * v) // (N - nr))
    S = sum(t ** (d + 1) for t in range(1, v + 1))
    C, L = bestC_f(d, k, A, H)
    return H + C * S, H, L

def exact_count(d, k, A, v, r0, N, L):
    nr = n * r0
    H = max(1, (nr * v) // (N - nr))
    S = sum(t ** (d + 1) for t in range(1, v + 1))
    C = max(stageUnit(r, n, k, L, A, H) for r in range(d + 1))
    Cint = -(-C.numerator // C.denominator)
    return H + Cint * S, H, Cint

def best_for(d, k, m, W, B, blocks, D):
    best = None
    vmax = len(blocks.blk) - 1
    for v in range(1, vmax + 1):
        lowA = -(-(D * v + 1) // m)
        highA = (D * (v + 1)) // m
        if (m * highA - 1) // D != v: highA -= 1
        if lowA > highA: continue
        def nrN(A):
            r0 = int(blocks.BLK[v]); N = m * A * int(blocks.CNT[v]) - D * int(blocks.CNT1[v])
            return r0, N
        def ok(A):
            r0, N = nrN(A)
            c = count_f(d, k, A, v, r0, N)
            return c is not None and c[0] <= B
        if not ok(highA): continue
        lo, hi = lowA, highA
        if ok(lo): hi = lo
        else:
            while hi - lo > 1:
                mid = (lo + hi) // 2
                if ok(mid): hi = mid
                else: lo = mid
        A = hi
        if best is None or A < best[0]:
            r0, N = nrN(A)
            c = count_f(d, k, A, v, r0, N)
            best = (A, v, r0, N, c[1], c[2])
    return best

if __name__ == "__main__":
    d = int(sys.argv[1]); logB = int(sys.argv[2]); B = 2.0 ** logB
    dens = [int(x) for x in sys.argv[3].split(',')]
    mlist = [int(x) for x in sys.argv[4].split(',')]
    for den in dens:
        k = n // den; D = k - 1
        a_guess = {2: 0.70, 4: 0.48, 8: 0.33, 16: 0.23}[den]
        tmax = int(max(mlist) * a_guess * den) + 6
        T = PrefixTable(d, tmax)
        best = None
        for m in mlist:
            vmax = int(m * a_guess * den) + 5
            for W in range(max(1, m // 4), int(1.2 * m) + 2):
                bl = FastBlocks(T, m, W, vmax)
                r = best_for(d, k, m, W, B, bl, D)
                if r and (best is None or r[0] < best[0]):
                    best = (r[0], m, W) + r[1:]
        A, m, W, v, r0, N, H, L = best
        cnt, He, Ci = exact_count(d, k, A, v, r0, N, L)
        ok = cnt <= 2 ** logB and n * r0 < N
        print(f"SO-MCA d={d} rate 1/{den} B=2^{logB}: m={m} W={W} v={v} A={A} e={n-A} radius={(n-A)/n:.6f} H={He} L={L} r0={r0} N={N} count bits {cnt.bit_length()} exact_ok={ok}")
        sys.stdout.flush()
