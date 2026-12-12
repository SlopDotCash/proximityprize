#!/usr/bin/env python3
"""Single-anchor profile inside the budget-relevant window (Task 1 refinement).

Uses the in-tree exact counters (copied unchanged into intree_copy/): for the reserved family at
level M (T avoiding the fibres +-1, |T| = size), the signed reciprocal-tree mode at the anchor 1
fixes L_T(1) in every field containing mu_n.  Allotting floor(h/K) sites of the anchor fibre to each
of K modes of one product class gives K-mode lists at agreement k + 2h - 1 + floor(h/K).
L(K) = max over product classes of the sum of the K largest mode populations in the generated pool
(a lower bound for the true top-K sum, since the pool is a subset of all modes).
"""
import sys
from pathlib import Path

# Validate before importing the counters: an unknown profile used to
# fall through the dispatch and crash on the unbound `out`, extra
# arguments were silently dropped, and a non-positive limit produced
# an empty pool reported as a profile. The counters live one directory
# up (scripts/probes/probe_oriented_fiber_lists.py); the old
# 'intree_copy' path does not exist in the tree, so every run crashed
# with ModuleNotFoundError before doing any work.
_PROFILES = {"half": 400, "eighth": 400, "sixteenth": 400, "quarter": 4200}
if not 2 <= len(sys.argv) <= 3 or sys.argv[1] not in _PROFILES:
    sys.exit("usage: anchor_profile.py {half|eighth|sixteenth|quarter} [LIMIT]")
try:
    _limit = int(sys.argv[2]) if len(sys.argv) > 2 else _PROFILES[sys.argv[1]]
except ValueError:
    sys.exit(f"LIMIT must be an integer, got {sys.argv[2]!r}")
if _limit <= 0:
    sys.exit("LIMIT must be positive: a non-positive limit profiles an empty pool")
sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
sys.dont_write_bytecode = True
from probe_oriented_fiber_lists import signature_pool, oriented_counter
n = 1 << 30

def profile(order, size, levels, deviations, limit, Ks):
    h = n // order
    count = oriented_counter(order, size)
    rows = [[] for _ in range(order)]
    pool = signature_pool(order // 4, levels, deviations, size, limit)
    for population, signature in pool:
        hist = count(signature)
        for exponent, amount in enumerate(hist):
            if amount:
                rows[exponent % order].append(amount)
    best = {}
    for r, row in enumerate(rows):
        row.sort(reverse=True)
        acc = 0
        for i, q in enumerate(row, 1):
            acc += q
            if i in Ks and acc > best.get(i, (0,))[0]:
                best[i] = (acc, r)
    out = []
    for K in Ks:
        if K in best:
            L, r = best[K]
            g = h // K
            e = n - (size + 1) * h + 1 - g
            out.append((K, g, e, L, r))
    return out, len(pool)

if __name__ == "__main__":
    which = sys.argv[1]
    Ks = [1, 2, 3, 4, 5, 6, 7, 8, 10, 14, 16, 20, 32, 64, 128, 256, 512, 1024, 2048, 4096]
    if which == "half":
        out, npool = profile(64, 33, range(3, 8), 3, _limit, Ks)
    elif which == "eighth":
        out, npool = profile(128, 17, range(1, 4), 2, _limit, Ks)
    elif which == "sixteenth":
        out, npool = profile(128, 9, range(0, 3), 2, _limit, Ks)
    elif which == "quarter":
        out, npool = profile(64, 17, range(1, 6), 3, _limit, Ks)
    print(f"pool of {npool} unsigned signatures")
    print("K | gain g = floor(h/K) | errors e | words (lower bound) | product class")
    for K, g, e, L, r in out:
        print(f"{K} | {g:,} | {e:,} | {L:,} | {r}")
