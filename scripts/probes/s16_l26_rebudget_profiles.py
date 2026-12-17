#!/usr/bin/env python3
"""Lane 26 (swarm 2026-12-16): re-budget the PositiveJetCoverMca profiles.

Question (synthesis lead 3). `FieldSizeProjection.absolute_error` bounds the number of
MCA-bad scalars by `limit = floor(P_BLS / 2^128)` at the `PositiveJetCoverMca.safe` radii.
A field with `|F| < limit * 2^128` needs a smaller exceptional count `B' = floor(|F|/2^128)`.
Here we keep every cover-shape parameter of the four in-tree profiles (multiplicity m,
weight W, first-jet shapes, total-degree caps, hence the rank cover and the `topCut`
table) and move only the agreement A and the incidence cut L. For each budget we find the
smallest A (largest safe error count N - A) whose charge, computed by the in-tree
`evaluate` (exact integer replay of the Lean `payment` quantity), is at most B'.

Exact integer arithmetic; imports the in-tree replays. Output: the re-budgeted profile
(A, H, dimension, cover rank, surplus, charge) per field and rate. This is a probe: the
Lean statement is a separate obligation (it replays the same numbers by `decide`).
"""
import math
import sys
from probe_positive_jet_covers import PROFILES, blocks, evaluate, N
import probe_positive_jet_covers as cov
import probe_positive_jet_mca as mca

P_BLS = mca.P
FIELDS = [
    ("P_BLS (reference)", P_BLS),
    ("p0^8, p0 = 3*2^30+1", (3 * 2**30 + 1) ** 8),
    ("M127^2, M127 = 2^127-1", (2**127 - 1) ** 2),
    ("M31^8, M31 = 2^31-1", (2**31 - 1) ** 8),
    ("BabyBear^8, p = 15*2^27+1", (15 * 2**27 + 1) ** 8),
    ("p0^7", (3 * 2**30 + 1) ** 7),
    ("2^255 (every field of order at least 2^255)", 2**255),
    ("Goldilocks^4", (2**64 - 2**32 + 1) ** 4),
]


def evaluate_any(rate, agreement, m, w, cut, fs, caps, ranks):
    """`probe_positive_jet_covers.evaluate` without its two side checks: the minimality of
    the height when it is forced up to caps[0] (the Lean certificate only needs
    (H + 1) * gap > loss and H >= caps[0]) and the fixed `10^9 * lower < P_BLS-budget`
    sanity bound. All counted quantities are the same integers."""
    k = N // rate
    if not all(f + 2 * b <= w and (k - 1) * caps[b] <= m * agreement for b, f in enumerate(fs)):
        return None
    dimension = moment = 0
    for b, f in enumerate(fs):
        for t in range(caps[b] + 1):
            for a in range(max(0, min(t - b, f) + 1)):
                slots = m * agreement - (k - 1) * t + a + 2 * b
                if slots <= 0:
                    return None
                dimension += slots
                moment += t * slots
    gap = dimension - N * sum(ranks)
    if gap <= 0:
        return None
    loss = moment - N * sum(t * r for t, r in enumerate(ranks))
    height = max(caps[0], loss // gap)
    surplus = (height + 1) * gap - loss
    assert surplus > 0
    c3, c2, low = cov.charges(k, agreement, height, cut)
    lower = low * sum(t * t for t in range(caps[0] + 1))
    cost = height + lower
    for b, cap in enumerate(caps[:-1]):
        t = cap - b
        j = 1 + 2 * k * max(t - 1, 0)
        cost += c3 * j**3 + c2 * t * j * j
    return height, dimension, sum(ranks), surplus, cost


def charge(rate, a, m, w, cut, fs, caps, ranks, budget):
    if not (k_of(rate) <= cut < a):
        return None
    return evaluate_any(rate, a, m, w, cut, fs, caps, ranks)


def k_of(rate):
    return N // rate


def best_A(rate, m, w, cutf, fs, caps, ranks, budget, a0):
    """Smallest A >= a0 with charge <= budget, the incidence cut being cutf(A).
    The charge is decreasing in A on the scanned range (checked by the caller at A - 1)."""
    def ok(A):
        r = charge(rate, A, m, w, cutf(A), fs, caps, ranks, budget)
        return r is not None and r[-1] <= budget
    if ok(a0):
        return a0
    lo, step = a0, 1 << 16
    hi = a0 + step
    while not ok(hi):
        lo, step = hi, step * 2
        hi = min(N, hi + step)
        if lo >= N:
            return None
    while hi - lo > 1:
        mid = (lo + hi) // 2
        if ok(mid):
            hi = mid
        else:
            lo = mid
    return hi


# The profiles written into _S16L26RebudgetedJetCover.lean (`profile8`), budget floor(p0^8/2^128):
# (A, H, L, r, N, C3, C2, B) per rate; m, W, v and the shapes are the in-tree ones.
LEAN_PROFILE8 = [
    (743978843, 262, 552085747, 66036, 72216577690209, 4786, 16066293439393,
     6405638590368513454132),
    (503253971, 311, 287311723, 100008, 111177044279925, 13322, 22886516980868,
     3376723996381286713866),
    (339408045, 439, 152265874, 111434, 124845329217672, 45319, 38992658759405,
     2152458516092245245004),
    (230390362, 523, 83314617, 137477, 156281433205887, 133861, 57720676469761,
     1181690451835617761500),
]


def replay_lean_profile8(ranks_of):
    budget = (3 * 2**30 + 1) ** 8 // 2**128
    for i, (A, H, L, r, dim, C3, C2, B) in enumerate(LEAN_PROFILE8):
        rate, a, m, w, cut, fs, caps, *_ = PROFILES[i]
        res = charge(rate, A, m, w, L, fs, caps, ranks_of[i], budget)
        assert res is not None and res[0] == H and res[1] == dim and res[2] == r
        assert res[-1] <= budget
        assert cov.charges(N // rate, A, H, L) == (C3, C2, B)
        print(f"  Lean profile8 rate 1/{rate}: safe {N - A}, H {H}, charge {res[-1]} <= "
              f"budget8 {budget}: OK", flush=True)


def main():
    quick = "--quick" in sys.argv
    ranks_of = {}
    for i, p in enumerate(PROFILES):
        rate, a, m, w, cut, fs, caps, *_ = p
        ranks_of[i], _, _ = blocks(m, w, fs, caps[0])
    print("== replay of the Lean profile8 constants", flush=True)
    replay_lean_profile8(ranks_of)
    for name, q in FIELDS:
        budget = q // 2**128
        print(f"== {name}: log2|F| = {math.log2(q):.3f}, budget = {budget} "
              f"(log2 {math.log2(budget):.3f}, P_BLS budget / this = "
              f"{(P_BLS // 2**128) / budget:.3f})", flush=True)
        for i, p in enumerate(PROFILES):
            rate, a, m, w, cut, fs, caps, *_ = p
            ranks = ranks_of[i]
            k = N // rate
            # fixed incidence cut, then a scan of the cut around the agreement shift
            # start below the in-tree agreement when the budget exceeds the P_BLS count
            a0 = a if budget <= P_BLS // 2**128 else a - 20000000
            A1 = best_A(rate, m, w, lambda A: cut, fs, caps, ranks, budget, a0)
            bestA, bestcut = A1, cut
            # incidence cuts at a fixed fraction of the way from k to A
            for lam in ([] if quick else [x / 20 for x in range(4, 20)]):
                cf = lambda A, lam=lam: k + int(lam * (A - k))
                Ac = best_A(rate, m, w, cf, fs, caps, ranks, budget, a0)
                if Ac is not None and (bestA is None or Ac < bestA):
                    bestA, bestcut = Ac, cf(Ac)
            if A1 is not None:
                # cuts shifted with the agreement, as in the first run that produced profile8
                for frac in [x / 100 for x in range(80, 121, 2)]:
                    c = int(cut + (A1 - a) * frac)
                    Ac = best_A(rate, m, w, lambda A, c=c: c, fs, caps, ranks, budget, a0)
                    if Ac is not None and (bestA is None or Ac < bestA):
                        bestA, bestcut = Ac, c
            if bestA is not None and A1 is not None:
                # local refinement of the cut at the best agreement
                for c in range(max(k, bestcut - 4000000), min(bestA, bestcut + 4000001), 250000):
                    Ac = best_A(rate, m, w, lambda A, c=c: c, fs, caps, ranks, budget, a0)
                    if Ac is not None and Ac < bestA:
                        bestA, bestcut = Ac, c
            if bestA is None:
                print(f"  rate 1/{rate}: no agreement A <= N meets the budget with this shape "
                      f"and the scanned cuts", flush=True)
                continue
            r = charge(rate, bestA, m, w, bestcut, fs, caps, ranks, budget)
            loss = bestA - a
            print(f"  rate 1/{rate}: in-tree safe {N - a}; re-budgeted safe {N - bestA} "
                  f"(floor {N - bestA + 1}), loss {loss}; A = {bestA}, cut = {bestcut}, "
                  f"fixed-cut A = {A1}", flush=True)
            print(f"    H, dimension, cover_rank, surplus, charge = {r}; "
                  f"slack = {budget - r[-1]}", flush=True)
            prev = charge(rate, bestA - 1, m, w, bestcut, fs, caps, ranks, budget)
            assert prev is None or prev[-1] > budget
            # Johnson comparison at this rate: (n - e)^2 <= n (k - 1) means beyond Johnson
            e = N - bestA
            print(f"    beyond Johnson: {(N - e) ** 2 <= N * (k - 1)}", flush=True)
    print("LIMIT: fixed cover shapes (m, W, first-jet shapes, caps, topCut); only A and the "
          "incidence cut move. A re-optimised shape could do better.")


if __name__ == "__main__":
    main()
