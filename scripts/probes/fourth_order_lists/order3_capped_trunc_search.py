"""Search for capped and truncated order-three list profiles (ThirdOrderCappedLists).

A profile (k, A, m, W, v, c) uses the support of eligible exponents (D = k-1, L = mA,
b1+2b2+3b3 <= W) with b3 <= c and total jet degree <= v.  It certifies the budget B when

  * D v < m A                      (every jet slice t <= v is nonempty),
  * 2^30 capBlock(m,W,v,c) < capSource(D, mA, W, v, c)          (surplus),
  * tiered(A, k, k, v, c) <= B     (the list charge with c order-three stages),
  * k <= A <= 2^30 and c <= W/3.

For fixed (m, W, c) and v, the least A is the maximum of three thresholds: the surplus threshold
floor((2^30 R + D S1)/(m S0)) + 1 (with R = capBlock, S0 = sum_t C(t), S1 = sum_t t C(t)), the
slice threshold floor(D v/m) + 1 and the budget threshold (binary search, exact integers).
"natural" marks m A <= D (v+1) (v is the natural jet cap of the untruncated support);
"truncated" marks a strict truncation.

Usage: order3_capped_trunc_search.py RATE BUDGET MLO MHI WLO WHI CLO CHI VMAX [JOBS]
  RATE in {2,4,8,16}; BUDGET is 'bls' (floor(P_BLS/2^128)) or an integer e >= 128, meaning the
  budget 2^(e-128) of every prime p >= 2^e (255, 246, 224, ...).  Every v <= VMAX is tried.
Prints the command line, the windows, the best profile per cap c, the ten best profiles overall,
and edge flags (m-edge, W-edge, c-edge, v-edge) for each reported optimum.
"""
import sys
import time
from multiprocessing import Pool
import numpy as np
from capcore import n, budget_of, tsub, Tables

G = {}


def budget_table(k, B, vmax, cmax):
    """Ab[e][v] = least A in [k, n] with tiered(A,k,k,v,e) <= B (n+1 if none)."""
    f3 = [j * (1 + 2 * k * tsub(j, 1)) ** 3 for j in range(vmax + 1)]
    f2 = [j * (1 + 2 * k * tsub(j, 1)) ** 2 for j in range(vmax + 1)]
    F3 = [0]
    for x in f3:
        F3.append(F3[-1] + x)
    S2 = []
    acc = 0
    for x in f2:
        acc += x
        S2.append(acc)
    N3 = (n - k + 1) * (n - k + 2) * (n - k + 3)
    N2 = (n - k + 1) * (n - k + 2)

    def fits(A, T, s2):
        a = A - k
        return N3 * T + N2 * s2 * (a + 3) <= B * (a + 1) * (a + 2) * (a + 3)

    tab = np.full((cmax + 1, vmax + 1), n + 1, dtype=np.int64)
    for e in range(cmax + 1):
        lo_start = k
        for v in range(vmax + 1):
            T = F3[v + 1] - F3[v + 1 - min(e, v + 1)]
            if not fits(n, T, S2[v]):
                break  # monotone in v: every larger v fails too
            lo, hi = lo_start, n
            if fits(lo, T, S2[v]):
                A = lo
            else:
                while hi - lo > 1:
                    mid = (lo + hi) // 2
                    if fits(mid, T, S2[v]):
                        hi = mid
                    else:
                        lo = mid
                A = hi
            tab[e, v] = A
            lo_start = A
    return tab


def init(den, bkey, vmax, lmax, clo, chi):
    k = n // den
    G["k"] = k
    G["D"] = k - 1
    G["vmax"] = vmax
    G["T"] = Tables(vmax, lmax)
    G["Ab"] = budget_table(k, budget_of(bkey), vmax, chi)
    pre = G["T"].pre3
    caps = {}
    for c in range(clo, chi + 1):
        q = np.zeros_like(pre)
        sh = 3 * (c + 1)
        if c + 1 <= vmax and sh <= lmax:
            q[c + 1:, sh:] = pre[:vmax + 1 - (c + 1), :lmax + 1 - sh]
        caps[c] = pre - q
    G["caps"] = caps


def scan_m(args):
    m, wlo, whi, clo, chi = args
    k, D, vmax = G["k"], G["D"], G["vmax"]
    T = G["T"]
    lmax = T.Lmax
    out = []
    ts = np.arange(vmax + 1, dtype=np.int64)[:, None]
    for W in range(wlo, whi + 1):
        z = np.arange(W + m, dtype=np.int64)[None, :]
        rows = (T.pre3[ts, np.clip(W + m - (z + ts), 0, lmax)]
                - T.pre3[ts, np.clip(W - (z + ts), 0, lmax)])
        for c in range(clo, min(chi, W // 3) + 1):
            cap = G["caps"][c]
            cw1 = cap[:, W + 1]
            cols = cw1[:, None] - cap[ts, np.clip(W - z, 0, lmax)]
            blk = np.minimum(rows, cols).sum(axis=1)
            R = np.cumsum(blk)
            S0 = np.cumsum(cw1)
            S1 = np.cumsum(cw1 * ts[:, 0])
            vs = ts[:, 0]
            ok = S0 > 0
            As = np.where(ok, (n * R + D * S1) // np.maximum(m * S0, 1) + 1, n + 1)
            Alo = (D * vs) // m + 1
            A = np.maximum(np.maximum(As, Alo), np.maximum(G["Ab"][c], k))
            v = int(np.argmin(A))
            a = int(A[v])
            if a <= n:
                out.append((a, m, W, v, c, "natural" if m * a <= D * (v + 1) else "truncated"))
    return out


def search(den, bkey, mlo, mhi, wlo, whi, clo, chi, vmax, jobs=3):
    """All feasible (A, m, W, v, c, kind), sorted by A (one least A per (m, W, c))."""
    lmax = whi + mhi + 2
    with Pool(jobs, initializer=init, initargs=(den, bkey, vmax, lmax, clo, chi)) as pool:
        res = []
        for part in pool.imap_unordered(scan_m, [(m, wlo, whi, clo, chi)
                                                 for m in range(mlo, mhi + 1)]):
            res.extend(part)
    res.sort()
    return res


def edges(r, mlo, mhi, wlo, whi, clo, chi, vmax):
    a, m, W, v, c, kind = r
    e = []
    if m in (mlo, mhi):
        e.append("m-edge")
    if W in (wlo, whi):
        e.append("W-edge")
    if c in (clo, chi):
        e.append("c-edge")
    if c == W // 3:
        e.append("uncapped(c=W/3)")
    if v == vmax:
        e.append("v-edge")
    return " ".join(e)


def main():
    # Refuse impossible parameters before printing the command line:
    # a budget exponent below 128 silently became a fractional budget
    # (2^(e-128) < 1), an unsupported rate searched the wrong k, an
    # empty window or a cap window above every W/3 reported
    # "0 feasible" for a search that never ran, and extra arguments
    # were dropped.
    argv = sys.argv[1:]
    if len(argv) not in (9, 10):
        sys.exit("usage: order3_capped_trunc_search.py RATE BUDGET MLO MHI WLO WHI CLO CHI VMAX [JOBS]")
    if not all(x.isascii() and x.isdigit() for x in [argv[0]] + argv[2:]):
        sys.exit("usage: order3_capped_trunc_search.py RATE BUDGET MLO MHI WLO WHI CLO CHI VMAX [JOBS]")
    try:
        den, bkey = int(argv[0]), argv[1]
        if bkey != "bls" and (not bkey.isdecimal() or int(bkey) < 128):
            sys.exit(f"BUDGET must be 'bls' or an integer exponent >= 128, got {bkey!r}")
        mlo, mhi, wlo, whi, clo, chi, vmax = map(int, argv[2:9])
        jobs = int(argv[9]) if len(argv) > 9 else 3
    except ValueError:
        sys.exit(f"RATE, the windows, VMAX and JOBS must be integers, got {argv!r}")
    if den not in (2, 4, 8, 16):
        sys.exit(f"RATE must be one of 2, 4, 8, 16, got {den}")
    if mlo < 1 or mlo > mhi or wlo < 0 or wlo > whi or clo < 0 or clo > chi or vmax < 0:
        sys.exit(f"need 1 <= MLO <= MHI, 0 <= WLO <= WHI, 0 <= CLO <= CHI and VMAX >= 0, "
                 f"got m=[{mlo},{mhi}] W=[{wlo},{whi}] c=[{clo},{chi}] vmax={vmax}")
    if clo > whi // 3:
        sys.exit(f"CLO={clo} exceeds every W/3 in the window (max {whi // 3}); no cap is ever tried")
    if jobs < 1:
        sys.exit(f"JOBS must be positive, got {jobs}")
    win = (mlo, mhi, wlo, whi, clo, chi, vmax)
    print("command: python3 order3_capped_trunc_search.py " + " ".join(argv))
    print(f"windows: rate 1/{den}, budget {bkey}, m in [{mlo},{mhi}], W in [{wlo},{whi}], "
          f"c in [{clo},{chi}] (c <= W/3), v in [0,{vmax}]")
    sys.stdout.flush()
    t0 = time.time()
    res = search(den, bkey, mlo, mhi, wlo, whi, clo, chi, vmax, jobs)
    best_c = {}
    for r in res:
        best_c.setdefault(r[4], r)
    for c in sorted(best_c):
        a, m, W, v, cc, kind = best_c[c]
        print(f"  c={c:3d}: A={a} errors={n - a} m={m} W={W} v={v} [{kind}] "
              f"{edges(best_c[c], *win)}")
    print("ten best:")
    for r in res[:10]:
        a, m, W, v, c, kind = r
        print(f"  A={a} errors={n - a} ({(n - a) / n:.6f} n) m={m} W={W} v={v} c={c} [{kind}] "
              f"{edges(r, *win)}")
    print(f"[{time.time() - t0:.0f}s, {len(res)} feasible (m,W,c) triples]")


if __name__ == "__main__":
    main()
