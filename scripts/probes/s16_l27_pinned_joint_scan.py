#!/usr/bin/env python3
"""Lane 27: joint re-optimisation of the MCA support profiles under the pinned stage price with
retained heights (the charge of `S16L27PinnedShiftedProduction`).

Coordinate descent over (m, W, fs, v, caps), starting from the better Lean profile at each rate.
Each pass screens all moves with rectangular-cover ranks, then re-scores the best few with parents.
Grade ranks use the best rectangular cover plus a searched cubic-Taylor parent per cell
(`h < 2, i < 7, j < 11, k < 11`, closed form of `probe_cubic_parent_mca.check_parent`); on the
Lean profiles this search reproduces the Lean ranks exactly. Exact integers; analysis only.
"""
import sys
from multiprocessing import Pool
sys.path.insert(0, "scripts/probes")
from s16_l27_pinned_joint_lib import N, least, ranks_parents
import probe_cubic_parent_mca as CP
from probe_shaped_cubic_mca import checked_profiles

BEST = [335774564, 577781914, 740334393, 848899590]


def descend_caps(k, m, W, fs, caps, ranks):
    caps = list(caps)
    cur = least(k, m, W, fs, caps, ranks)
    if cur is None:
        return None, caps
    improved = True
    while improved:
        improved = False
        for b in range(1, len(caps)):
            lo = max(b, caps[b + 1] if b + 1 < len(caps) else b)
            for c in range(lo, caps[b - 1] + 1):
                if c != caps[b]:
                    trial = caps[:b] + [c] + caps[b + 1:]
                    a = least(k, m, W, fs, trial, ranks)
                    if a is not None and a < cur:
                        cur, caps, improved = a, trial, True
    return cur, caps


def evaluate(args):
    k, m, W, fs, caps, search = args
    if m < 1 or any(f < 0 or f + 2 * b > W for b, f in enumerate(fs)) or len(fs) != len(caps):
        return None
    if W + m > 255:
        return None
    v0 = caps[0]
    ranks, _ = ranks_parents(m, W, fs, v0 + 4, tmax=80 if search else -1)
    best = None
    for v in range(v0 - 2, v0 + 5):
        cs = [max(min(c + v - v0, v), b) for b, c in enumerate(caps)]
        cs[0] = v
        if search:
            a, cs = descend_caps(k, m, W, fs, cs, ranks[: v + 1])
        else:
            a = least(k, m, W, fs, cs, ranks[: v + 1])
        if a is not None and (best is None or a < best[0]):
            best = (a, m, W, list(fs), cs)
    return best


def moves(m, W, fs, caps):
    for dm in (-4, -2, -1, 1, 2, 4, 8):
        yield m + dm, W, fs, caps
    for dW in (-2, -1, 1, 2):
        yield m, W + dW, [min(f, W + dW - 2 * b) for b, f in enumerate(fs)], caps
        yield m, W + dW, [max(0, f + dW) for f in fs], caps
    for b in range(len(fs)):
        for df in (-2, -1, 1, 2):
            g = list(fs)
            g[b] += df
            yield m, W, g, caps
    if len(fs) > 2:
        yield m, W, fs[:-1], caps[:-1]
    for dm in (1, 2, 3):
        for dW in (1, 2):
            g = [f + dW for f in fs]
            yield m + dm, W + dW, g, caps
            if W + dW - 2 * len(fs) >= 1:
                yield m + dm, W + dW, g + [min(2, W + dW - 2 * len(fs))], caps + [caps[-1]]
    b = len(fs)
    if W - 2 * b >= 0:
        for f in sorted({0, 1, max(0, fs[-1] - 3), min(W - 2 * b, fs[-1])}):
            yield m, W, fs + [f], caps + [caps[-1]]


def main():
    import json, os
    cubic = list(CP.PROFILES)
    shaped = list(checked_profiles())
    starts = [cubic[0], cubic[1], shaped[2], shaped[3]]
    if os.environ.get("L27_START"):
        starts = json.load(open(os.environ["L27_START"]))
    rates = [int(r) for r in os.environ.get("L27_RATES", "0,1,2,3").split(",")]
    with Pool(7) as pool:
        for i, d in enumerate(starts):
            if i not in rates:
                continue
            k = N // d["rate"]
            cur = pool.map(evaluate, [(k, d["m"], d["W"], d["fs"], d["cs"], True)])[0]
            print(f"1/{d['rate']} start safe={N - cur[0]} vs_lane27={N - cur[0] - BEST[i]}", flush=True)
            for it in range(80):
                cands = list(moves(*cur[1:]))
                screen = pool.map(evaluate, [(k,) + c + (False,) for c in cands])
                order = sorted((r[0], j) for j, r in enumerate(screen) if r)[:7]
                res = [r for r in pool.map(evaluate, [(k,) + cands[j] + (True,) for _, j in order]) if r]
                if not res:
                    break
                nxt = min(res)
                if nxt[0] >= cur[0]:
                    break
                cur = nxt
                print(f"  pass {it}: safe={N - cur[0]} vs_lane27={N - cur[0] - BEST[i]} m={cur[1]} "
                      f"W={cur[2]} fs={cur[3]} caps={cur[4]}", flush=True)
            print(f"1/{d['rate']} final safe={N - cur[0]} vs_lane27={N - cur[0] - BEST[i]} m={cur[1]} "
                  f"W={cur[2]} fs={cur[3]} caps={cur[4]}", flush=True)


if __name__ == "__main__":
    main()
