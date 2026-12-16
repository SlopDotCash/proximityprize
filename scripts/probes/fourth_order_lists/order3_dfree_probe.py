"""Probe: does a coarse degree D > k-1 help the order-3 tiered profile at fixed budget?
For D = lam*(k-1) the jet cap is mA <= D(v+1) and the source is sum_t C3(t,W+1)(mA - Dt)_+.
Usage: order3_dfree_probe.py RATE BUDGET LAMLIST MLO MHI WLO WHI
"""
import sys, time
from fractions import Fraction as Fr
if len(sys.argv) == 8 and not all(x.isascii() and x.isdigit() for x in [sys.argv[1]] + sys.argv[4:8]):
    sys.exit("usage: order3_dfree_probe.py RATE BUDGET LAMLIST MLO MHI WLO WHI")
from fo4core import n, BUDGETS, Prefix, block_rows
from order3_tiered_search import make_budget

# Refuse impossible parameters before printing the command line: an
# unsupported rate or budget key tracebacked with KeyError, extra
# arguments were dropped, and an empty m/W window or a non-positive
# lambda reported "no certifying profile" for a search that never ran.
if len(sys.argv) != 8:
    sys.exit("usage: order3_dfree_probe.py RATE BUDGET LAMLIST MLO MHI WLO WHI")
try:
    den = int(sys.argv[1]); bkey = sys.argv[2]
    lams = [Fr(x) for x in sys.argv[3].split(',')]
    mlo, mhi, wlo, whi = map(int, sys.argv[4:8])
except (ValueError, ZeroDivisionError):
    sys.exit(f"RATE, LAMLIST and the windows must be numeric, got {sys.argv[1:]!r}")
if den not in (2, 4, 8, 16):
    sys.exit(f"RATE must be one of 2, 4, 8, 16, got {den}")
if bkey not in BUDGETS:
    sys.exit(f"BUDGET must be one of {sorted(BUDGETS)}, got {bkey!r}")
if not lams or any(lam <= 0 for lam in lams):
    sys.exit("LAMLIST must be a comma-separated list of positive fractions")
if mlo < 1 or mlo > mhi or wlo < 0 or wlo > whi:
    sys.exit(f"need 1 <= MLO <= MHI and 0 <= WLO <= WHI, got m=[{mlo},{mhi}] W=[{wlo},{whi}]")
print("command: python3 " + " ".join([__import__("os").path.basename(sys.argv[0])] + sys.argv[1:]))
k = n // den
afrac = {2: 0.70, 4: 0.48, 8: 0.33, 16: 0.23}[den]
vmax = int(mhi * afrac * den) + 6
P = Prefix(3, vmax)
fits = make_budget(k, BUDGETS[bkey], "tiered", vmax)
for lam in lams:
    D = int(lam * (k - 1))
    best = None
    t0 = time.time()
    for m in range(mlo, mhi + 1):
        vm = min(vmax, int(m * afrac * den / lam) + 6)
        for W in range(wlo, whi + 1):
            blk, cnt = block_rows(P, m, W, vm)
            R = C0 = C1 = 0
            e = W // 3
            for v in range(vm + 1):
                R += blk[v]; C0 += cnt[v]; C1 += v * cnt[v]
                lowA, highA = -(-(D * v + 1) // m), (D * (v + 1)) // m
                if lowA > highA or C0 == 0:
                    continue
                A = max(lowA, (n * R + D * C1) // (m * C0) + 1, k)
                if A > highA or not fits(highA, v, e):
                    continue
                if not fits(A, v, e):
                    lo, hi = A, highA
                    while hi - lo > 1:
                        mid = (lo + hi) // 2
                        lo, hi = (lo, mid) if fits(mid, v, e) else (mid, hi)
                    A = hi
                if best is None or A < best[0]:
                    best = (A, m, W, v)
    if best is None:
        print(f"rate 1/{den} B={bkey} D={float(lam):.3f}(k-1): no certifying profile with m in "
              f"[{mlo},{mhi}], W in [{wlo},{whi}] [{time.time()-t0:.0f}s]")
        sys.stdout.flush()
        continue
    A, m, W, v = best
    edge = " ".join(x for x, c in (("m-edge", m in (mlo, mhi)), ("W-edge", W in (wlo, whi))) if c)
    print(f"rate 1/{den} B={bkey} D={float(lam):.3f}(k-1): best A={A} errors={n-A} ({(n-A)/n:.6f} n) m={m} W={W} v={v} {edge} [{time.time()-t0:.0f}s]")
    sys.stdout.flush()
