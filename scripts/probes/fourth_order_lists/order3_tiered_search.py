"""Order-3 list profiles under the tiered (per-stage-order) list bound.

The certificate side is exactly ThirdOrderAllWidthLists.Profile.Sound (D = k-1, L = mA, jet cap
v with mA <= D(v+1), n * blockBudget < sourceBudget).  The list side replaces
directJetCommonOrderSum (2^30) A k k v 3 by

    tiered(A,k,k,v,e,3) = sum_{i<e} P_3(A) (v-i) (1+2k(v-i-1))^3 + directJetCommonOrderSum ... v 2

with e = floor(W/3): the separant chain selects Y_3 at most jetDegree Q 3 <= floor(W/3) times
(SeparantChain.length_filter_le_jetDegree; the partition support has b1+2b2+3b3 <= W), its jet
weights strictly decrease, and every other stage has order <= 2.

Usage: order3_tiered_search.py RATE BUDGET(bls|246|255) MODE(tiered|common) MLO MHI WLO WHI
Prints the five best (A, m, W, v) and the error counts.
"""
import sys
import time
from fractions import Fraction as Fr
if __name__ == "__main__" and len(sys.argv) == 8 and not all(x.isascii() and x.isdigit() for x in [sys.argv[1]] + sys.argv[4:8]):
    sys.exit("usage: order3_tiered_search.py RATE BUDGET MODE MLO MHI WLO WHI")
from fo4core import n, BUDGETS, tsub, Prefix, block_rows, dsip


def make_budget(k, B, mode, vmax):
    K = k
    f3 = [j * (1 + 2 * K * tsub(j, 1)) ** 3 for j in range(vmax + 1)]
    f2 = [j * (1 + 2 * K * tsub(j, 1)) ** 2 for j in range(vmax + 1)]
    S2 = [0] * (vmax + 1)
    S3 = [0] * (vmax + 1)
    acc2 = acc3 = 0
    for j in range(vmax + 1):
        acc2 += f2[j]
        acc3 += f3[j]
        S2[j] = acc2
        S3[j] = acc3
    N3 = (n - k + 1) * (n - k + 2) * (n - k + 3)
    N2 = (n - k + 1) * (n - k + 2)

    def top(v, e):
        return sum(f3[tsub(v, i)] for i in range(e))

    def fits(A, v, e):
        D3 = (A - k + 1) * (A - k + 2) * (A - k + 3)
        D2 = (A - k + 1) * (A - k + 2)
        if mode == "common":
            return N3 * S3[v] <= B * D3
        # N3*T/D3 + N2*S2/D2 <= B  <=>  N3*T*D2 + N2*S2*D3 <= B*D3*D2
        return N3 * top(v, e) * D2 + N2 * S2[v] * D3 <= B * D3 * D2
    return fits


def least_A(k, m, W, fits, P, vmax):
    D = k - 1
    blk, cnt = block_rows(P, m, W, vmax)
    R = C0 = C1 = 0
    best = None
    e = W // 3
    for v in range(vmax + 1):
        R += blk[v]
        C0 += cnt[v]
        C1 += v * cnt[v]
        lowA, highA = -(-(D * v + 1) // m), (D * (v + 1)) // m
        if lowA > highA or C0 == 0:
            continue
        A = max(lowA, (n * R + D * C1) // (m * C0) + 1)
        if A > highA or not fits(highA, v, e):
            continue
        if not fits(A, v, e):
            lo, hi = A, highA  # fits(hi), not fits(lo)
            while hi - lo > 1:
                mid = (lo + hi) // 2
                lo, hi = (lo, mid) if fits(mid, v, e) else (mid, hi)
            A = hi
        if best is None or A < best[0]:
            best = (A, v)
    return best


def search(den, bkey, mode, mlo, mhi, wlo, whi, verbose=True):
    k = n // den
    B = BUDGETS[bkey]
    afrac = {2: 0.70, 4: 0.48, 8: 0.33, 16: 0.23}[den]
    vmax = int(mhi * afrac * den) + 6
    P = Prefix(3, vmax)
    fits = make_budget(k, B, mode, vmax)
    found = []
    t0 = time.time()
    for m in range(mlo, mhi + 1):
        vm = min(vmax, int(m * afrac * den) + 6)
        for W in range(wlo, whi + 1):
            r = least_A(k, m, W, fits, P, vm)
            if r is not None:
                found.append((r[0], m, W, r[1]))
    found.sort()
    if verbose:
        print(f"windows: m in [{mlo},{mhi}], W in [{wlo},{whi}], natural jet cap v <= {vmax}")
        for A, m, W, v in found[:5]:
            edge = " ".join(x for x, c in (("m-edge", m in (mlo, mhi)),
                                            ("W-edge", W in (wlo, whi))) if c)
            print(f"rate 1/{den} B={bkey} [{mode}]: A={A} errors={n - A} m={m} W={W} v={v} "
                  f"({(n - A) / n:.6f} n) {edge}")
        print(f"  [{time.time() - t0:.0f}s, {len(found)} feasible (m,W) pairs]")
    return found


if __name__ == "__main__":
    # Refuse impossible parameters before printing the command line:
    # an unknown MODE silently ran the tiered bound under the bogus
    # label, an unsupported rate or budget tracebacked with KeyError,
    # extra arguments were dropped, and an empty m/W window reported
    # "0 feasible" for a search that never ran.
    if len(sys.argv) != 8:
        sys.exit("usage: order3_tiered_search.py RATE BUDGET MODE MLO MHI WLO WHI")
    try:
        den = int(sys.argv[1]); bkey = sys.argv[2]; mode = sys.argv[3]
        mlo, mhi, wlo, whi = map(int, sys.argv[4:8])
    except ValueError:
        sys.exit(f"RATE and the windows must be integers, got {sys.argv[1:]!r}")
    if den not in (2, 4, 8, 16):
        sys.exit(f"RATE must be one of 2, 4, 8, 16, got {den}")
    if bkey not in BUDGETS:
        sys.exit(f"BUDGET must be one of {sorted(BUDGETS)}, got {bkey!r}")
    if mode not in ("tiered", "common"):
        sys.exit(f"MODE must be 'tiered' or 'common', got {mode!r}")
    if mlo < 1 or mlo > mhi or wlo < 0 or wlo > whi:
        sys.exit(f"need 1 <= MLO <= MHI and 0 <= WLO <= WHI, got m=[{mlo},{mhi}] W=[{wlo},{whi}]")
    print("command: python3 " + " ".join([__import__("os").path.basename(sys.argv[0])] + sys.argv[1:]))
    search(den, bkey, mode, mlo, mhi, wlo, whi)
