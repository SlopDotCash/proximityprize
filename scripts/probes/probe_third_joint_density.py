#!/usr/bin/env python3
"""Exact joint-cap optimization, boundary tests, and production-scale density.

The rank formula is a specialization of the existing taylor-intervals.md.
New Lean modules certify the single joint-cap product optimum and a
multiplicative initial-term rank interface. This probe certifies no MCA floor.
Run from the repository root with python3 -B.
"""

import argparse
from fractions import Fraction
from functools import cache
from itertools import product
import json
from pathlib import Path
import subprocess
import tempfile

from flint import fmpq_mat, nmod_mat
import probe_third_joint_kernels as old

if not __debug__:
    raise RuntimeError("assertions must remain enabled")

N = 2**30
PRIME = 52435875175126190479447740508185965837690552500527637822603658699938581184513
BUDGET = PRIME // 2**128
# s, i, j, weight slack, joint slack, last slack, gain.
RULES = (
    (1, 0, 0, 1, 0, 0, 1),
    (1, 0, 0, 2, 1, 0, 2),
    (1, 0, 0, 3, 1, 1, 3),
    (1, 1, 0, 1, 1, 0, 2),
    (1, 1, 0, 2, 1, 1, 3),
    (1, 0, 1, 2, 1, 1, 3),
    (1, 2, 0, 1, 1, 1, 3),
)


def joint(s, i, j, b, q):
    return min(3 * s, 3 * b, b + i + j, (6 * b + 3 * i) // 4, s + 2 * q, b + 2 * q, b + q + i // 2)


def both(s, i, j, b, q, r):
    B = min(2 * q, q + r)
    return min(
        3 * s,
        2 * s + r,
        3 * b,
        2 * b + r,
        b + i + j,
        b + i + r,
        (6 * b + 3 * i) // 4,
        (4 * b + 2 * i + r) // 3,
        s + B,
        b + B,
        (2 * b + i + B) // 2,
    )


@cache
def dp(a):
    return max(
        [0]
        + [
            rule[-1] + dp(tuple(x - y for x, y in zip(a, rule)))
            for rule in RULES
            if all(x >= y for x, y in zip(a, rule))
        ]
    )


def checks():
    # Verify resources against actual polynomial supports and substitutions.
    for rule, (name, lead, b, q, g) in zip(RULES, old.RULES):
        r = max(e[3] for e in old.PARENTS[name]) - lead[3]
        assert tuple(lead[:3]) + (b, q, r, g) == rule
    for a in product(range(7), repeat=6):
        assert both(*a) == dp(a), a
    for a in product(range(10), repeat=5):
        assert joint(*a) == old.gain((*a[:3], 0), *a[3:])[0], a
    # Dropping the parity inequality incorrectly predicts five rather than four.
    assert joint(3, 1, 1, 3, 1) == 4
    assert min(9, 9, 5, 21 // 4, 5, 5) == 5
    # Separate cap optimizations do not commute.
    a = (2, 0, 0, 4, 1, 0)
    assert both(*a) == dp(a) == 3
    assert joint(*a[:5]) == both(*a[:4], 10, a[5]) == 4
    # Actual third-contact matrices, independently built by multinomials.
    count = 0
    for t in range(5):
        for W in range(3 * t + 1):
            for K in range(t + 1):
                for L in range(K + 1):
                    source = [
                        e
                        for e in old.exponents(t)
                        if old.weight(e) <= W and e[2] + e[3] <= K and e[3] <= L
                    ]
                    # The direct product basis supplies an upper bound on each
                    # homogeneous block, not the compressed-endpoint equality.
                    for c in range(3 * t + 2):
                        predicted = sum(
                            e[2]
                            + 2 * e[3]
                            + both(e[0], e[1], e[2], W - old.weight(e), K - e[2] - e[3], L - e[3])
                            < c
                            for e in source
                        )
                        mat = old.matrix(t, source, c)
                        if not mat or not source:
                            actual = 0
                        else:
                            actual = fmpq_mat(mat).rank()
                            assert actual <= predicted
                            for p in (2, 3, 65537):
                                assert (
                                    nmod_mat([[x % p for x in row] for row in mat], p).rank()
                                    <= predicted
                                )
                        assert actual <= predicted
                        count += 1
    source = [e for e in old.exponents(2) if e[3] == 0 and e[2] <= 1]
    mat = old.matrix(2, source, 4)
    assert len(source) == old.rank(mat) == 5
    for p in (2, 3, 65537):
        assert nmod_mat([[x % p for x in row] for row in mat], p).rank() == 5
    print(
        "exact checks:",
        7**6,
        "two-cap optimizations;",
        10**5,
        "joint optimizations;",
        count,
        "block comparisons",
    )
    dp.cache_clear()
    old.gain.cache_clear()


def enumerate_rows(exe, A, D, m, W, H):
    raw = subprocess.check_output(
        [str(exe), str(A), str(D), str(m), str(W), str(H)], text=True, timeout=300
    )
    result = [tuple(map(int, line.split())) for line in raw.splitlines()]
    assert len(result) == sum(min(K, W // 3) + 1 for K in range(W // 2 + 1))
    assert all(len(row) == 17 for row in result)
    return result


def reference(A, D, m, W, H, K, L):
    S = R = C = J = 0
    V = min(H, (m * A - 1) // D)
    for t in range(V + 1):
        for s, i, j, l in old.exponents(t):
            I = i + 2 * j + 3 * l
            if I > W or j + l > K or l > L:
                continue
            mult = H + 1 - t
            S += mult * (m * A - D * t)
            C += mult
            J += mult * t
            # DP is independent of the eleven-term formula used in C++.
            g = dp((s, i, j, W - I, K - j - l, L - l))
            R += mult * max(0, m - s - g)
    return S, R, C, J


def validate_enumerator(exe):
    count = 0
    for A, D in ((2, 1), (3, 2), (7, 3)):
        for m, W, H in product((1, 3, 5), (0, 2, 5, 7), (0, 4, 12)):
            for row in enumerate_rows(exe, A, D, m, W, H):
                K, L = row[:2]
                assert row[2:6] == reference(A, D, m, W, H, K, L)
                count += 1
    dp.cache_clear()
    print("independent C++/Python count comparisons:", count)


def production(exe):
    # Agreements from ShiftedCubicMca.profile at 7810c24d; these are
    # comparison targets, never claimed as new floors by this script.
    profiles = (
        ("half", 2, 739064229, 28, 2000),
        ("quarter", 4, 497041839, 36, 2000),
        ("eighth", 8, 334308381, 48, 2500),
        ("sixteenth", 16, 225561402, 62, 3000),
    )
    expected = (
        (12, 8, 1315162430411168444, 1203033583, 229),
        (16, 9, 2354734658225331330, 2095865533, 244),
        (21, 12, 5889147547392295006, 5094579929, 280),
        (26, 14, 13098655433937392688, 11058382943, 343),
    )
    for (name, den, A, W, H), exp in zip(profiles, expected):
        k = N // den
        D, m = k - 1, 48
        V = (m * A - 1) // D
        assert V <= H
        rows = enumerate_rows(exe, A, D, m, W, H)
        next_rows = enumerate_rows(exe, A, D, m, W, H + 1)
        best = max(rows, key=lambda row: Fraction(row[2], row[3]))
        baseline = max(
            (row for row in rows if row[0] == W // 2), key=lambda row: Fraction(row[2], row[3])
        )
        assert best[:4] == exp[:4]
        # Source and rank are affine in scalar height for H >= V.
        candidates = []
        for row, nxt in zip(rows, next_rows):
            K, L, S, R = row[:4]
            assert row[:2] == nxt[:2]
            slope = nxt[2] - S - N * (nxt[3] - R)
            margin = S - N * R
            if slope > 0:
                h = max(V, H - margin // slope + int(margin % slope == 0))
                surplus = margin + (h - H) * slope
                assert surplus > 0
                assert h == V or surplus - slope <= 0
                candidates.append((h, K, L, surplus, slope))
            else:
                assert margin + (V - H) * slope <= 0
        tight = min(candidates)
        assert tight[0] == exp[4]
        # Independently rerun the tight profile, including the previous height.
        row = next(r for r in enumerate_rows(exe, A, D, m, W, tight[0]) if r[:2] == tight[1:3])
        previous = next(
            r for r in enumerate_rows(exe, A, D, m, W, tight[0] - 1) if r[:2] == tight[1:3]
        )
        assert row[2] - N * row[3] == tight[3] > 0
        assert previous[2] - N * previous[3] <= 0
        T = k * (W - 2) + 4
        coefficient = 2 * T**4 + 8 * k * (2 * W + 1) * T**3 + 12 * k * k * W * (W + 1) * T * T
        old_charge = Fraction(tight[0] * V * coefficient, 24)
        # This is the old full-envelope regular charge, not a lower bound
        # on actual bad labels or an obstruction to proper auxiliary cuts.
        assert old_charge > BUDGET
        print(
            json.dumps(
                dict(
                    rate=name,
                    m=m,
                    W=W,
                    H=H,
                    V=V,
                    caps=best[:2],
                    source=best[2],
                    rank=best[3],
                    surplus=best[2] - N * best[3],
                    density=str(Fraction(best[2], N * best[3])),
                    improvement_ratio=str(Fraction(best[2] * baseline[3], best[3] * baseline[2])),
                    unique_binding_rank_units=best[6:],
                    tight=tight,
                    old_full_envelope_budget_multiple_floor=old_charge // BUDGET,
                )
            )
        )


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--checks-only", action="store_true")
    args = parser.parse_args()
    checks()
    with tempfile.TemporaryDirectory(prefix="third-joint-density-", dir="/tmp") as tmp:
        exe = Path(tmp) / "counts"
        source = Path(__file__).with_name("third_joint_density.cpp")
        subprocess.run(
            ["g++", "-O3", "-std=c++17", "-Wall", "-Wextra", str(source), "-o", str(exe)],
            check=True,
            timeout=60,
        )
        validate_enumerator(exe)
        if not args.checks_only:
            production(exe)
    print("PASS. No new MCA/LIST/P2 floor is certified.")


if __name__ == "__main__":
    main()
