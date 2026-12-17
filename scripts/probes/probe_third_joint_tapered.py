#!/usr/bin/env python3
"""Exact comparison on the four actual replay_graded_layers schedules.

Two production enumerations, all-cap difference arrays, a finite dynamic
program, rational full charges and exact small physical matrices. The new
charged profiles improve these schedules, not the stronger component bounds.
No optimizer, network service, floating-point rank or Lean trust extension.
"""

from fractions import Fraction
from itertools import product, combinations_with_replacement
from math import prod
from pathlib import Path
import subprocess
import tempfile

from replay_graded_layers import PROFILES
from probe_third_joint_grade_count import (
    BUDGET,
    N,
    P,
    charge,
    local_bound,
    physical_columns,
    matrix_ranks,
)
from probe_third_joint_product_rank import exponents, weight, gain

# den, cap, charged agreement, exact source moments and local rank
RESULTS = [
    (2, 152, 725954410, 801785833, 384758715847, 131780834200),
    (4, 194, 479063281, 1808953903, 1047589140159, 174736946236),
    (8, 231, 316711252, 4118706006, 3053607908795, 262140585147),
    (16, 271, 210466114, 9566367039, 9228102637095, 409401473708),
]
PRICE_FLOORS = (725954410, 479059666, 316711252, 210466114)
STRONGER_FIRST_FAILURES = (351459877, 599662225, 763069706, 869444372)


def data(m, v, K, bands):
    return " ".join(map(str, [m, v, K, len(bands)] + [x for pair in bands for x in pair]))


def run(exe, mode, m, v, K, bands):
    raw = subprocess.check_output(
        [str(exe), mode], input=data(m, v, K, bands), text=True, timeout=180
    )
    return [tuple(map(int, row.split())) for row in raw.splitlines()]


def expand(v, bands):
    return [next(w for start, w in reversed(bands) if start <= t) for t in range(v + 1)]


def python_rows(m, v, K, bands):
    out = []
    for t, W in enumerate(expand(v, bands)):
        C = R = 0
        for e in exponents(t):
            if weight(e) <= W and e[2] + e[3] <= K:
                C += 1
                R += max(0, m - e[0] - gain(*e[:3], W - weight(e), K - e[2] - e[3]))
        out.append((t, K, C, R))
    return out


def tests(exe):
    # Saturation includes the parity boundary W=2K+1, every finite product length
    # covered by the Lean theorem, and all resource-zero boundaries here.
    cases = 0
    for s, i, j, l, z in product(range(5), repeat=5):
        W = i + 2 * j + 3 * l + z
        g0 = min(3 * s, 3 * z, z + i + j, (6 * z + 3 * i) // 4)
        assert gain(s, i, j, z, W // 2 - j - l) == g0
        cases += 1
    count_cases = 0
    for m, v, W in product((0, 3, 6), (0, 3, 6), (0, 3, 7)):
        bands = [(0, W)]
        if v >= 3 and W:
            bands += [(3, W - 1)]
        all_caps = run(exe, "caps", m, v, W // 2, bands)
        expected = sorted(row for K in range(W // 2 + 1) for row in python_rows(m, v, K, bands))
        assert all_caps == expected
        for K in range(W // 2 + 1):
            rows = python_rows(m, v, K, bands)
            target = (
                sum(r[2] for r in rows),
                sum(r[0] * r[2] for r in rows),
                sum(r[3] for r in rows),
            )
            a = run(exe, "interval", m, v, K, bands)[0]
            b = run(exe, "grades", m, v, K, bands)[0]
            assert a == b and a[:3] == target
            count_cases += 1
    dp_cases = 0
    for m, v, W in product((1, 4), (0, 3), (0, 6)):
        bands = [(0, W)]
        width = W // 2 + 1
        cs = [[0] * width for _ in range(v + 1)]
        rs = [[0] * width for _ in range(v + 1)]
        for cap in range(width):
            for t, _, count, rank in python_rows(m, v, cap, bands):
                cs[t][cap], rs[t][cap] = count, rank
        for A in (1, N // 2, N):
            all_paths = (
                tuple(reversed(p)) for p in combinations_with_replacement(range(width), v + 1)
            )
            brute = max(
                sum(
                    cs[t][c] * (m * A - (N // 4 - 1) * t) - N * rs[t][c] for t, c in enumerate(path)
                )
                for path in all_paths
            )
            assert dynamic_program(cs, rs, m, N // 4, A)[0] == brute
            dp_cases += 1
    matrices = 0
    for m, v, W in product((1, 3, 5), (0, 1, 2), (0, 3, 6)):
        ws = [max(0, W - t) for t in range(v + 1)]
        for capped in (False, True):
            ks = [w // 2 if not capped else min(1, w // 2) for w in ws]
            bound = local_bound(m, v, ws, ks)
            for x, y in ((0, 0), (1, 1)):
                ranks = matrix_ranks(physical_columns(m, v, ws, ks, x, y))
                assert all(r <= bound for r in ranks)
                matrices += 4
    # Universal symbolic basis: 1,T,...; V,B,C times every scalar power;
    # E*T^4,...,E*T^(m-1). At m=5 it has 21 elements in every field.
    assert matrix_ranks(physical_columns(5, 1, [3, 3], [1, 1])) == (21,) * 4
    doubled = sum(
        max(
            0,
            5
            - e[0]
            - 2
            * min(
                3 * e[0],
                3 * (3 - weight(e)),
                3 - weight(e) + e[1] + e[2],
                (6 * (3 - weight(e)) + 3 * e[1]) // 4,
            ),
        )
        for t in range(2)
        for e in exponents(t)
        if weight(e) <= 3
    )
    assert doubled == 20
    print(
        f"PASS {cases} saturation cases, {count_cases} independent count cases, "
        f"{dp_cases} exhaustive DP cases, {matrices} physical ranks, double-saving counterexample 21>20",
        flush=True,
    )


def dynamic_program(C, R, m, k, A):
    """Best integer surplus for all nonincreasing K(t), with a maximizing path.

    At last cap K, the previous cap ranges over j>=K. The suffix maximum
    therefore gives precisely all feasible prefixes, by induction on t.
    """
    width = len(C[0])
    previous = [0] * width
    parents = []
    for t, (counts, ranks) in enumerate(zip(C, R)):
        current = [0] * width
        choices = [0] * width
        best, index = previous[-1], width - 1
        for cap in range(width - 1, -1, -1):
            if previous[cap] > best:
                best, index = previous[cap], cap
            current[cap] = best + counts[cap] * (m * A - (k - 1) * t) - N * ranks[cap]
            choices[cap] = index
        parents.append(choices)
        previous = current
    cap = max(range(width), key=lambda c: previous[c])
    best = previous[cap]
    path = [0] * len(C)
    for t in reversed(range(len(C))):
        path[t] = cap
        cap = parents[t][cap]
    assert all(a >= b for a, b in zip(path, path[1:]))
    assert best == sum(C[t][c] * (m * A - (k - 1) * t) - N * R[t][c] for t, c in enumerate(path))
    return best, path


def production(exe):
    for p, result, price_floor, record in zip(
        PROFILES, RESULTS, PRICE_FLOORS, STRONGER_FIRST_FAILURES
    ):
        d, oldA, m, v, u, b, J, bands, Z0, T0, R0 = p
        den, K, A, C, T, R = result
        assert d == den
        k = N // d
        ws = expand(v, bands)
        assert all(a >= b for a, b in zip(ws, ws[1:]))
        assert max(u * t + b * w for t, w in enumerate(ws)) <= J
        assert 4 <= k <= A <= N and m * (A - 1) > (k - 1) * v
        c = bands[0][1] // 3
        assert c > 0 and v > 0 and u > 0
        assert all(w < 3 * (c + 1) for w in ws)
        delta = max(0, J - u - 3 * b)
        cost = max(u, b + 2 * delta)
        sheets = prod(u + i * b for i in range(4))
        assert u + 3 * b <= k - 1 and u <= b + delta and sheets <= Fraction(k * N * cost, A)
        D2 = 2 * c * v
        D1 = 2 * D2**2
        D0 = 2 * D1**2
        assert max(k - 1, D0) < P
        expected = (C, T, R, Z0, T0, R0)
        assert run(exe, "interval", m, v, K, bands)[0] == expected
        assert run(exe, "grades", m, v, K, bands)[0] == expected
        # No cap changes the source or bound at K=floor(max W/2).
        saturated = run(exe, "interval", m, v, bands[0][1] // 2, bands)[0]
        assert saturated == (Z0, T0, R0) * 2
        surplus = m * A * C - (k - 1) * T - N * R
        assert surplus > 0
        rank_floor = (N * R + (k - 1) * T) // (m * C) + 1
        assert m * (rank_floor - 1) * C - (k - 1) * T <= N * R
        full_price = charge(k, A, v, c, J, u, b)
        assert full_price <= BUDGET
        assert charge(k, price_floor, v, c, J, u, b) <= BUDGET
        assert charge(k, price_floor - 1, v, c, J, u, b) > BUDGET
        assert A == max(price_floor, rank_floor)
        assert N - A + 1 < record
        cost4 = max(u, b + 2 * max(0, J - u - 4 * b))
        regular4_full = Fraction(J * (k * cost4) ** 4, prod(u + i * b for i in range(5)))
        assert regular4_full > BUDGET
        print(
            f"1/{d}: K={K}, A={A}, gain={oldA - A}, first_failure>={N - A + 1}, "
            f"surplus={surplus}, rank_floor={rank_floor}, price_floor={price_floor}, "
            f"charge_ceiling={-(-full_price.numerator // full_price.denominator)}, "
            f"fourth_regular_at_full_agreement/budget>{regular4_full // BUDGET}",
            flush=True,
        )


def quarter_optimality(exe):
    d, oldA, m, v, u, b, J, bands, *_ = PROFILES[1]
    width = bands[0][1] // 2 + 1
    rows = run(exe, "caps", m, v, width - 1, bands)
    assert len(rows) == (v + 1) * width
    C = [[0] * width for _ in range(v + 1)]
    R = [[0] * width for _ in range(v + 1)]
    for index, (t, cap, count, rank) in enumerate(rows):
        assert index == t * width + cap
        C[t][cap], R[t][cap] = count, rank
    # Independent constant-ceiling interval sums check every column of the table,
    # including its degree moment. The selected path is constant on active jets.
    for cap in range(width):
        counted = run(exe, "interval", m, v, cap, bands)[0]
        assert counted[:3] == (
            sum(c[cap] for c in C),
            sum(t * c[cap] for t, c in enumerate(C)),
            sum(r[cap] for r in R),
        )
    outcomes = (
        (479059666, -3537617180680491),
        (479063280, -797542336369),
        (479063281, 181101725154),
    )
    for A, expected in outcomes:
        best, path = dynamic_program(C, R, m, N // d, A)
        assert best == expected
        assert all(path[t] >= min(t, 194) for t in range(v + 1))
        assert all(path[t] == 194 for t in range(195, v + 1))
        assert best == sum(
            C[t][194] * (m * A - (N // d - 1) * t) - N * R[t][194] for t in range(v + 1)
        )
        print(f"quarter all 0<=K(t)<=218 nonincreasing: A={A}, max surplus={best}", flush=True)
    print(
        "PASS all 211554 grade/cap cells; quarter optimum A=479063281 in this fixed family",
        flush=True,
    )


def main():
    if not __debug__:
        raise RuntimeError("Run with assertions enabled")
    source = Path(__file__).with_name("third_joint_tapered_count.cpp")
    with tempfile.TemporaryDirectory(prefix="third-joint-tapered-", dir="/tmp") as temp:
        exe = Path(temp) / "counter"
        subprocess.run(
            [
                "g++",
                "-std=c++17",
                "-O3",
                "-Wall",
                "-Wextra",
                "-Werror",
                str(source),
                "-o",
                str(exe),
            ],
            check=True,
        )
        tests(exe)
        production(exe)
        quarter_optimality(exe)


if __name__ == "__main__":
    main()
