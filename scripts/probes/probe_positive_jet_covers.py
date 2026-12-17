#!/usr/bin/env python3
"""Exact replay of PositiveJetCoverMca, with independent cover certificates.

Only Python's standard library is used. Every block has a matching and a
cover of equal size, checked independently of the matching search. This
certifies optimality among arbitrary matrices with that fixed zero pattern,
not the rank of the Taylor matrix and not global MCA optimality. Lean proves
the unconditional MCA statements separately, without trusting this program.
"""

from itertools import product
from probe_positive_jet_mca import N, BUDGET, below, charges
from probe_positive_jet_matching import maximum_matching, verify, small_checks

# rate, agreement, multiplicity, weight, incidence cut, first-jet caps,
# total-degree caps, H, source dimension, cover rank, surplus, charge
PROFILES = [
    (
        2,
        739294168,
        44,
        18,
        547048257,
        [18, 16, 14, 12, 10, 8, 6, 3, 1],
        [60] * 9,
        1141,
        71176261282309,
        66036,
        89552269,
        154055195642260784456965362723623804307,
    ),
    (
        4,
        497310883,
        42,
        26,
        281424558,
        [26, 24, 22, 20, 18, 16, 14, 12, 9, 7, 5, 2],
        [77] * 6 + [76] * 6,
        1361,
        108153022812885,
        100008,
        445234962,
        154013654777260274072180635834691698884,
    ),
    (
        8,
        334421518,
        40,
        33,
        146250208,
        [31, 29, 27, 25, 23, 21, 19, 16, 14, 11, 9, 6, 4],
        [98] * 9 + [97] * 4,
        1937,
        120710501029272,
        111434,
        756642185,
        154087738797040593060745018896208693592,
    ),
    (
        16,
        225774454,
        39,
        39,
        77401883,
        [37, 36, 34, 32, 30, 27, 25, 23, 20, 18, 15, 12, 10, 7, 4],
        [129] * 8 + [128] * 3 + [127] * 4,
        2293,
        149374049997447,
        137477,
        339647741,
        154046175568905969896855356767361889929,
    ),
]


def high_count(t, lo, hi, a, b):
    if a + b > t:
        return 0
    return max(0, below(t - a - b, max(hi - b, 0)) - below(t - a - b, max(lo - b, 0)))


def boundaries():
    # Includes impossible thresholds, empty/reversed intervals, and t=0.
    for t in range(7):
        rows = [(b, e) for b in range(t + 1) for e in range(t - b + 1)]
        for lo, hi, a, b in product(range(10), range(10), range(9), range(9)):
            literal = sum(lo <= u + 2 * e < hi and u >= b and t - u - e >= a for u, e in rows)
            assert high_count(t, lo, hi, a, b) == literal


def blocks(m, w, fs, degree):
    new, old, corrections = [], [], []
    for t in range(degree + 1):
        total = previous = 0
        for z in range(w + m):
            lo, hi = max(w - z - t, 0), max(w + m - z - t, 0)
            rows = [
                (b, e)
                for e in range(t + 1)
                for b in range(max(0, lo - 2 * e), min(t - e + 1, hi - 2 * e))
            ]
            columns = [
                (a, b)
                for b, f in enumerate(fs)
                for a in range(max(0, min(f, t - b) + 1))
                if max(w - z, 0) <= a + 2 * b <= w
            ]
            assert len(rows) == high_count(t, lo, hi, 0, 0)
            old_cost = min(len(rows), len(columns))
            cut = 0 if len(rows) <= len(columns) else t + 1
            best = old_cost
            for b in range(1, len(fs) + 1):
                candidate = high_count(t, lo, hi, 0, b) + sum(v < b for _, v in columns)
                if candidate < best:
                    best, cut = candidate, b
            if best < old_cost:
                corrections.append((t, z, cut))
            covered_rows = {i for i, (b, e) in enumerate(rows) if b >= cut}
            covered_columns = {j for j, (a, b) in enumerate(columns) if b < cut}
            assert len(covered_rows) + len(covered_columns) == best
            edges = [
                [i for i, (v, e) in enumerate(rows) if v >= b and t - v - e >= a]
                for a, b in columns
            ]
            # Verify our particular rectangular cover, not the search's cover.
            matching, _, _ = maximum_matching(edges, len(rows))
            assert verify(edges, len(rows), matching, covered_columns, covered_rows) == best
            total += best
            previous += old_cost
        new.append(total)
        old.append(previous)
    return new, old, corrections


def evaluate(rate, agreement, m, w, cut, fs, caps, ranks):
    k = N // rate
    assert all(c >= d for c, d in zip(caps, caps[1:]))
    assert all(f + 2 * b <= w and (k - 1) * caps[b] <= m * agreement for b, f in enumerate(fs))
    dimension = moment = 0
    for b, f in enumerate(fs):
        for t in range(caps[b] + 1):
            for a in range(max(0, min(t - b, f) + 1)):
                slots = m * agreement - (k - 1) * t + a + 2 * b
                assert slots > 0
                assert (
                    slots - 1 + (k - 1) * (t - a - b) + (k - 2) * a + (k - 3) * b
                    == m * agreement - 1
                )
                dimension += slots
                moment += t * slots
    gap = dimension - N * sum(ranks)
    assert gap > 0
    loss = moment - N * sum(t * r for t, r in enumerate(ranks))
    height = max(caps[0], loss // gap)
    surplus = (height + 1) * gap - loss
    assert surplus > 0 and height * gap - loss <= 0
    c3, c2, low = charges(k, agreement, height, cut)
    lower = low * sum(t * t for t in range(caps[0] + 1))
    cost = height + lower
    for b, cap in enumerate(caps[:-1]):
        t = cap - b
        j = 1 + 2 * k * max(t - 1, 0)
        cost += c3 * j**3 + c2 * t * j * j
    assert 10**9 * lower < BUDGET
    return height, dimension, sum(ranks), surplus, cost


def main():
    boundaries()
    small_checks()
    old_safe = [334353220, 576305477, 739279041, 847907946]
    for i, p in enumerate(PROFILES):
        rate, a, m, w, cut, fs, caps, *expected = p
        ranks, old, corrections = blocks(m, w, fs, caps[0])
        result = evaluate(rate, a, m, w, cut, fs, caps, ranks)
        assert result == tuple(expected) and result[-1] <= BUDGET
        adjacent = evaluate(rate, a - 1, m, w, cut, fs, caps, ranks)
        without = evaluate(rate, a, m, w, cut, fs, caps, old)
        assert adjacent[-1] > BUDGET and without[-1] > BUDGET
        print(
            f"rate=1/{rate} safe={N - a} floor={N - a + 1} gain={N - a - old_safe[i]}", flush=True
        )
        print(f"  H, dimension, cover_rank, surplus, charge = {result}", flush=True)
        print(
            f"  blocks={(caps[0] + 1) * (w + m)} corrections={len(corrections)} "
            f"rank_saving={sum(old) - sum(ranks)} budget_slack={BUDGET - result[-1]}",
            flush=True,
        )
        print(
            f"  A-1 charge={adjacent[-1]}; without_cover H={without[0]} charge={without[-1]}",
            flush=True,
        )
    print(
        "PASS: all four profiles, all support matching/cover witnesses, boundary and ablation tests"
    )
    print(
        "LIMIT: fixed-profile support optimality only; no actual Taylor-rank lower bound or prize closure"
    )


if __name__ == "__main__":
    main()
