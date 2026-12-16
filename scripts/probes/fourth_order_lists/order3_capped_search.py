"""Order-3 profiles with a cap b3 <= c on the weight-three exponent of the support (columns),
under the tiered list bound with e = min(c, floor(W/3)) order-three stages.

Columns of block (t,z) are triples (b1,b2,b3) with b3 <= c, sum <= t, weight in [W-z, W]:
countBelow3cap t l c = sum_{b3 <= min(c,t)} countBelow (t-b3) (l-3 b3).  Rows are unchanged
(the target monomials do not see the cap).  c >= floor(W/3) is the uncapped family.

Usage: order3_capped_search.py RATE BUDGET MLO MHI WLO WHI CLIST
"""

import sys as _sys

if __name__ == "__main__" and (len(_sys.argv) < 8):
    _sys.exit("usage: order3_capped_search.py DEN BKEY MLO MHI WLO WHI CAPS")
if __name__ == "__main__" and len(_sys.argv) == 8 and not all(x.isascii() and x.isdigit() for x in [_sys.argv[1]] + _sys.argv[3:7] + _sys.argv[7].split(",")):
    _sys.exit("usage: order3_capped_search.py RATE BUDGET MLO MHI WLO WHI CLIST")

import sys, time
import numpy as np
from fo4core import n, BUDGETS, tsub, Prefix
from order3_tiered_search import make_budget


class CapPrefix:
    def __init__(self, tmax, c):
        P2 = Prefix(2, tmax)
        self.S = 3 * tmax + 2
        S = self.S
        self.pre = np.zeros((tmax + 1, S + 1), dtype=np.int64)
        for t in range(tmax + 1):
            row = np.zeros(S + 1, dtype=np.int64)
            for b3 in range(min(c, t) + 1):
                sh = 3 * b3
                src = P2.C(t - b3, np.arange(S + 1 - sh))
                row[sh:] += src
            self.pre[t] = row
        self.full = Prefix(3, tmax)

    def Ccap(self, t, L):
        return self.pre[t, np.clip(L, 0, self.S)]


def blocks_cap(CP, m, W, vmax):
    z = np.arange(W + m, dtype=np.int64)
    blk, cnt = [], []
    for t in range(vmax + 1):
        rows = CP.full.C(t, np.maximum(W + m - (z + t), 0)) - CP.full.C(t, np.maximum(W - (z + t), 0))
        cW1 = int(CP.Ccap(t, W + 1))
        cols = cW1 - CP.Ccap(t, np.maximum(W - z, 0))
        blk.append(int(np.minimum(np.maximum(rows, 0), np.maximum(cols, 0)).sum()))
        cnt.append(cW1)
    return blk, cnt


def least_A_cap(k, m, W, c, fits, CP, vmax):
    D = k - 1
    blk, cnt = blocks_cap(CP, m, W, vmax)
    R = C0 = C1 = 0
    best = None
    e = min(c, W // 3)
    for v in range(vmax + 1):
        R += blk[v]; C0 += cnt[v]; C1 += v * cnt[v]
        lowA, highA = -(-(D * v + 1) // m), (D * (v + 1)) // m
        if lowA > highA or C0 == 0:
            continue
        A = max(lowA, (n * R + D * C1) // (m * C0) + 1)
        if A > highA or not fits(highA, v, e):
            continue
        if not fits(A, v, e):
            lo, hi = A, highA
            while hi - lo > 1:
                mid = (lo + hi) // 2
                lo, hi = (lo, mid) if fits(mid, v, e) else (mid, hi)
            A = hi
        if best is None or A < best[0]:
            best = (A, v)
    return best


if __name__ == "__main__":
    if len(sys.argv) != 8:
        sys.exit("usage: order3_capped_search.py RATE BUDGET MLO MHI WLO WHI CLIST")
    try:
        den = int(sys.argv[1]); bkey = sys.argv[2]
        mlo, mhi, wlo, whi = map(int, sys.argv[3:7])
        caps = [int(x) for x in sys.argv[7].split(',')]
    except ValueError:
        sys.exit("usage: order3_capped_search.py RATE BUDGET MLO MHI WLO WHI CLIST")
    if den not in (2, 4, 8, 16):
        sys.exit(f"RATE must be one of 2, 4, 8, 16, got {den}")
    if bkey not in BUDGETS:
        sys.exit(f"BUDGET must be one of {sorted(BUDGETS)}, got {bkey!r}")
    if mlo < 1 or mlo > mhi or wlo < 0 or wlo > whi or not caps or min(caps) < 0:
        sys.exit(f"need 1 <= MLO <= MHI, 0 <= WLO <= WHI and caps >= 0, "
                 f"got m=[{mlo},{mhi}] W=[{wlo},{whi}] caps={caps}")
    print("command: python3 " + " ".join([__import__("os").path.basename(sys.argv[0])] + sys.argv[1:]))
    print(f"windows: m in [{mlo},{mhi}], W in [{wlo},{whi}], natural jet cap only (no truncation)")
    k = n // den
    afrac = {2: 0.70, 4: 0.48, 8: 0.33, 16: 0.23}[den]
    vmax = int(mhi * afrac * den) + 6
    fits = make_budget(k, BUDGETS[bkey], "tiered", vmax)
    for c in caps:
        t0 = time.time()
        CP = CapPrefix(vmax, c)
        found = []
        for m in range(mlo, mhi + 1):
            vm = min(vmax, int(m * afrac * den) + 6)
            for W in range(wlo, whi + 1, 1):
                r = least_A_cap(k, m, W, c, fits, CP, vm)
                if r is not None:
                    found.append((r[0], m, W, r[1]))
        found.sort()
        if found:
            A, m, W, v = found[0]
            edge = " ".join(x for x, cc in (("m-edge", m in (mlo, mhi)),
                                             ("W-edge", W in (wlo, whi))) if cc)
            print(f"rate 1/{den} B={bkey} cap c={c}: best A={A} errors={n-A} ({(n-A)/n:.6f} n) m={m} W={W} v={v} {edge} [{time.time()-t0:.0f}s]")
        else:
            print(f"rate 1/{den} B={bkey} cap c={c}: none")
        sys.stdout.flush()
