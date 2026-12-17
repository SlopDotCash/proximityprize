#!/usr/bin/env python3
"""Lane 30: the note's large single-equation profiles under the Lean interpolation budget
and the region-priced shifted pinned chain (`S16L30Region.pcostRegion`).

Profile shape: f_b = W - 2b for b <= W // 2 (the full index triangle), constant jet cap v, every
block charged min(rows, columns) (CubicSupportBudget.defaultCut, no parents).  For each profile
the least agreement threshold A is found with the same conditions the Lean production checks:
an interpolation height H (Lean budget, `s16_l27_pinned_mca_scan.height`), the capacity bound,
the escape condition and H + pcostRegion <= floor(P_BLS / 2^128).
Arithmetic only; Lean decides the chosen constants.
"""
import sys
sys.path.insert(0, "scripts/probes")
from probe_positive_jet_mca import N, BUDGET
from s16_l27_pinned_mca_scan import height
import s16_l30_region_shifted_scan as S

NOTE = {2: (151, 65, 206), 4: (137, 85, 250), 8: (131, 99, 321), 16: (121, 107, 399)}
NOTE_SAFE = {2: 339232109, 4: 582020940, 8: 744143853, 16: 851488061}
LEAN = {2: 335959853, 4: 578055009, 8: 740685068, 16: 849320828}


def prefix(t, end):
    if end <= 0:
        return 0
    full = (t + 1) * (t + 2) // 2
    if end > 2 * t:
        return full
    if end <= t + 1:
        return (end + 1) ** 2 // 4
    return full - (2 * t - end + 2) ** 2 // 4


def ranks(m, W, v):
    out = []
    for t in range(v + 1):
        c = prefix(t, W + 1)
        total = 0
        for z in range(W + m):
            cols = c - prefix(t, W - z)
            rows = prefix(t, W + m - z - t) - prefix(t, W - z - t)
            total += min(rows, cols)
        out.append(total)
    return out


def profile(rate, m, W, v):
    e = W // 2
    return {"rate": rate, "m": m, "W": W, "fs": [W - 2 * b for b in range(e + 1)],
            "cs": [v] * (e + 1)}


def least(d, rk, lo=None):
    k = N // d["rate"]
    lo = k if lo is None else lo
    hi = N
    if S.ok(d, rk, hi, "flat") is None:
        return None, None
    while hi - lo > 1:
        mid = (lo + hi) // 2
        if S.ok(d, rk, mid, "flat") is not None:
            hi = mid
        else:
            lo = mid
    return hi, S.ok(d, rk, hi, "flat")


def main():
    for rate, (m, W, v) in NOTE.items():
        d = profile(rate, m, W, v)
        rk = ranks(m, W, v)
        A, H = least(d, rk)
        k = N // rate
        blocks = (v + 1) * (W + m)
        print(f"1/{rate} note profile m={m} W={W} v={v}: A={A} H={H} safe={N - A} "
              f"vs_lean={N - A - LEAN[rate]} vs_note={N - A - NOTE_SAFE[rate]} "
              f"blocks={blocks} window_steps={blocks * (W // 2 + 1)}", flush=True)



def ranks_shape(m, W, fs, v):
    """Sum over blocks of min(rows, columns) for a general shape f (defaultCut, no parents)."""
    out = []
    for t in range(v + 1):
        hist = [0] * (W + 2)
        for b, f in enumerate(fs):
            for a in range(0, min(f, t - b) + 1):
                if a + 2 * b <= W:
                    hist[a + 2 * b] += 1
        suffix = [0] * (W + 3)
        for i in range(W, -1, -1):
            suffix[i] = suffix[i + 1] + hist[i]
        total = 0
        for z in range(W + m):
            cols = suffix[max(0, W - z)]
            rows = prefix(t, W + m - z - t) - prefix(t, W - z - t)
            total += min(rows, cols)
        out.append(total)
    return out


def scan(rate, ms, Ws, vs, tops=None):
    best = None
    for m in ms:
        for W in Ws:
            for e in (tops or [W // 2]):
                if e > W // 2:
                    continue
                fs = [W - 2 * b for b in range(e + 1)]
                for v in vs:
                    d = {"rate": rate, "m": m, "W": W, "fs": fs, "cs": [v] * (e + 1)}
                    rk = ranks_shape(m, W, fs, v)
                    A, H = least(d, rk)
                    if A is None:
                        continue
                    if best is None or A < best[0]:
                        best = (A, H, m, W, e, v)
                        print(f"  1/{rate} m={m} W={W} e={e} v={v}: A={A} H={H} "
                              f"safe={N - A} vs_lean={N - A - LEAN[rate]}", flush=True)
    return best


def evaluate(rate, m, W, e, v):
    if not (0 <= e <= W // 2 and m > 0 and v > e):
        return None
    fs = [W - 2 * b for b in range(e + 1)]
    d = {"rate": rate, "m": m, "W": W, "fs": fs, "cs": [v] * (e + 1)}
    A, H = least(d, ranks_shape(m, W, fs, v))
    return None if A is None else (A, H)


def descend(rate, start):
    """Coordinate descent on (m, W, e, v); every accepted point is re-evaluated exactly."""
    cur = tuple(start)
    val = evaluate(rate, *cur)
    seen = {cur: val}
    for step in (8, 4, 2, 1):
        improved = True
        while improved:
            improved = False
            for i in range(4):
                for sgn in (1, -1):
                    nxt = list(cur)
                    nxt[i] += sgn * step
                    if i == 1 and cur[2] == cur[1] // 2:
                        nxt[2] = nxt[1] // 2
                    nxt = tuple(nxt)
                    if nxt not in seen:
                        seen[nxt] = evaluate(rate, *nxt)
                    r = seen[nxt]
                    if r is not None and (val is None or r[0] < val[0]):
                        cur, val, improved = nxt, r, True
                        print(f"  1/{rate} m,W,e,v={cur}: A={r[0]} H={r[1]} safe={N - r[0]} "
                              f"vs_lean={N - r[0] - LEAN[rate]}", flush=True)
    return cur, val


START = {2: (110, 45, 22, 150), 4: (100, 55, 27, 170), 8: (95, 65, 32, 210), 16: (90, 75, 37, 260)}

if __name__ == "__main__" and len(sys.argv) > 1 and sys.argv[1] == "scan":
    rate = int(sys.argv[2])
    scan(rate, range(40, 160, 10), range(15, 70, 6), range(50, 220, 20))

if __name__ == "__main__" and len(sys.argv) > 1 and sys.argv[1] == "descend":
    rate = int(sys.argv[2])
    cur, val = descend(rate, START[rate])
    print(f"1/{rate} best m,W,e,v={cur}: A={val[0]} H={val[1]} safe={N - val[0]} "
          f"vs_lean={N - val[0] - LEAN[rate]} blocks={(cur[3] + 1) * (cur[0] + cur[1])}")


if __name__ == "__main__" and len(sys.argv) == 1:
    main()


def least_onecubic(d, rk):
    """Least threshold under the 1d charge (s16_l30_onecubic_scan.cost): not formalised."""
    import s16_l30_onecubic_scan as O
    lo, hi = N // d["rate"], N
    if O.ok(d, rk, hi) is None:
        return None, None
    while hi - lo > 1:
        mid = (lo + hi) // 2
        if O.ok(d, rk, mid) is not None:
            hi = mid
        else:
            lo = mid
    return hi, O.ok(d, rk, hi)


if __name__ == "__main__" and len(sys.argv) > 1 and sys.argv[1] == "onecubic":
    for rate, (m, W, v) in NOTE.items():
        d = profile(rate, m, W, v)
        A, H = least_onecubic(d, ranks(m, W, v))
        print(f"1d charge, note profile 1/{rate} m={m} W={W} v={v}: A={A} H={H} "
              f"safe={N - A} vs_lean={N - A - LEAN[rate]} vs_note={N - A - NOTE_SAFE[rate]}",
              flush=True)
