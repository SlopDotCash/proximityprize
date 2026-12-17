#!/usr/bin/env python3
"""Exact replay for GradeDependentHalfMca and nested grade supports.

All budget calculations use integers/Fractions. Production rank checks are
finite diagnostics; the field-uniform rank and operational bounds are Lean
proofs. The probe also tests translated local matrices independently and
exhibits why a nonnested support cannot use an unguarded origin comparison.
"""

import argparse
from collections import defaultdict
from pathlib import Path

from probe_cubic_parent_mca import check_parent
from probe_positive_jet_covers import high_count
from probe_positive_jet_mca import N, BUDGET
from probe_shifted_cubic_mca import price
from probe_taylor_difference_filtration import coefficients, kernel

A = 739035165
OLD_A = 739064229
K = N // 2
M, W, V, H, L = 44, 19, 60, 1140, 547008121
BASE = (19, 17, 15, 13, 11, 9, 7, 5, 2)
CHARGE = 154085853944870046270943965407645265390
BLS = 52435875175126190479447740508185965837690552500527637822603658699938581184513

PARENTS = {
    (12, 32): (1, 0, 0, 0),
    (13, 31): (1, 0, 0, 0),
    (14, 30): (1, 0, 0, 0),
    (15, 29): (1, 0, 0, 0),
    (16, 28): (1, 0, 0, 0),
    (17, 27): (1, 0, 0, 0),
    (18, 26): (1, 0, 0, 0),
    (19, 25): (1, 0, 0, 0),
    (20, 24): (1, 0, 0, 0),
    (21, 23): (1, 0, 0, 0),
    (22, 22): (1, 0, 0, 0),
    (23, 21): (1, 0, 0, 0),
    (24, 20): (1, 0, 0, 0),
    (25, 19): (1, 0, 0, 0),
    (26, 18): (1, 0, 0, 0),
    (27, 17): (1, 0, 0, 0),
    (28, 16): (1, 0, 1, 0),
    (29, 15): (1, 0, 2, 0),
    (30, 14): (1, 0, 3, 0),
    (31, 13): (1, 0, 4, 0),
    (31, 14): (0, 0, 1, 0),
    (32, 12): (1, 0, 5, 0),
    (32, 13): (0, 0, 2, 0),
    (33, 12): (0, 0, 3, 0),
    (34, 11): (0, 0, 4, 0),
    (34, 12): (0, 0, 1, 0),
    (35, 10): (0, 0, 5, 0),
    (35, 11): (0, 0, 2, 0),
    (36, 10): (0, 0, 3, 0),
    (37, 9): (0, 0, 4, 0),
    (37, 10): (0, 0, 1, 0),
    (38, 9): (0, 0, 2, 0),
    (39, 8): (0, 0, 3, 0),
    (40, 8): (0, 0, 1, 0),
    (41, 7): (0, 0, 2, 0),
    (43, 6): (0, 0, 1, 0),
}
COVERS = {
    (45, 5): 1,
    (47, 4): 2,
    (48, 4): 1,
    (49, 3): 3,
    (50, 3): 2,
    (51, 2): 4,
    (51, 3): 1,
    (52, 2): 3,
    (53, 1): 5,
    (53, 2): 2,
    (54, 1): 4,
    (54, 2): 1,
    (55, 1): 3,
    (55, 2): 1,
    (56, 0): 5,
    (56, 1): 2,
    (56, 2): 1,
    (57, 0): 4,
    (57, 1): 2,
    (57, 2): 1,
    (58, 0): 3,
    (58, 1): 2,
    (58, 2): 1,
    (59, 0): 3,
    (59, 1): 2,
    (59, 2): 1,
    (60, 0): 3,
    (60, 1): 2,
    (60, 2): 1,
}


def shape(t):
    return tuple(
        f
        - (
            int(t >= 55) + int(t >= 57) + int(t >= 59)
            if b == 0
            else int(t >= 57) + int(t >= 59)
            if b == 1
            else int(t >= 59)
            if b == 2
            else 0
        )
        for b, f in enumerate(BASE)
    )


def block(t, z, f):
    support = [
        (t - a - b, a, b)
        for b, cap in enumerate(f)
        for a in range(cap + 1)
        if a + b <= t and max(W - z, 0) <= a + 2 * b <= W
    ]
    lo, hi = max(W - z - t, 0), max(W + M - z - t, 0)
    matrix = coefficients(t, support, lo, hi)
    cover, cut = min(
        (sum(b < q for _, a, b in support) + high_count(t, lo, hi, 0, q), q) for q in range(t + 2)
    )
    if (t, z) in PARENTS:
        bound, _, _ = check_parent(t, max(W - z, 0), hi, W, f, *PARENTS[t, z])
        cover = min(cover, bound)
    return support, matrix, cover, cut


def source_counts(agreement, shapes):
    """Independent literal sum and closed location sum, without huge X ranges."""
    dim = weighted = 0
    for t, fs in enumerate(shapes):
        for b, f in enumerate(fs):
            q = max(0, min(t - b, f) + 1)
            literal = sum(M * agreement + a + 2 * b - (K - 1) * t for a in range(q))
            closed = q * (M * agreement - (K - 1) * t + 2 * b) + q * (q - 1) // 2
            assert literal == closed and M * agreement >= (K - 1) * t
            dim += literal
            weighted += literal * (H + 1 - t)
    return dim, weighted


def arithmetic(ranks):
    fs = [shape(t) for t in range(V + 1)]
    assert all(fs[t + 1][b] <= fs[t][b] for t in range(V) for b in range(9))
    assert all(f + 2 * b <= W for row in fs for b, f in enumerate(row))
    row_cost = N * sum(r * (H + 1 - t) for t, r in enumerate(ranks))
    dim, variables = source_counts(A, fs)
    assert dim == 76940063166959 and variables - row_cost == 15315673
    assert sum(ranks) == 71392
    bill = price(K, A, L, H, [V] * 9)[0]
    assert bill == CHARGE <= BUDGET
    # Neighbor failure is only for this fixed profile and payment rule.
    _, next_variables = source_counts(A - 1, fs)
    assert next_variables <= row_cost
    assert price(K, A - 1, L, H + 1, [V] * 9)[0] > BUDGET
    # Restore the full positive support at every grade: it does not work here.
    old_ranks = [sum(block(t, z, BASE)[2] for z in range(W + M)) for t in range(V + 1)]
    _, uncut = source_counts(A, [BASE] * (V + 1))
    assert uncut <= N * sum(r * (H + 1 - t) for t, r in enumerate(old_ranks))
    assert OLD_A - A == 29064 and N - A == 334706659
    lean = (
        Path(__file__).resolve().parents[2]
        / "ArkLib/Research/ProximityGap/Frontier/GradeDependentHalfMca.lean"
    ).read_text()
    assert f"def safe : ℕ := {N - A}" in lean and f"def charge : ℕ := {CHARGE}" in lean
    assert f"⟨{A}, {K}, {M}, {W}, {V}, {H}, {L}, 71392, {dim}," in lean
    print(
        f"half safe={N - A}; gain={OLD_A - A}; rank={sum(ranks)}; "
        f"surplus={variables - row_cost}; scalar slack={BUDGET - bill}"
    )
    print(
        f"fixed-profile next-error variable deficit={row_cost - next_variables}; "
        f"next-height excess={price(K, A - 1, L, H + 1, [V] * 9)[0] - BUDGET}"
    )


def multiply(a, b):
    out = defaultdict(int)
    for d, x in a.items():
        for e, y in b.items():
            out[tuple(u + v for u, v in zip(d, e))] += x * y
    return {d: x for d, x in out.items() if x}


def local(column, center, received):
    """Direct expansion in (T,E,V,B), independent of normalized block formula."""
    x, u, a, b = column
    out = {(0, 0, a, b): 1}
    for factor, count in (
        ({(0, 0, 0, 0): center, (1, 0, 0, 0): 1}, x),
        ({(0, 0, 0, 0): received, (1, 0, 1, 0): 1, (2, 0, 0, 1): -1, (1, 1, 0, 0): 1}, u),
    ):
        for _ in range(count):
            out = multiply(out, factor)
    return out


def small_checks():
    controls = tests = 0
    for m in range(1, 5):
        for cap in range(1, 5):
            # The same positive pair can have a different cap at each grade.
            shapes = [[max(0, 2 - 2 * b - int(t >= 2)) for b in range(2)] for t in range(cap + 1)]
            cols = [
                (x, t - a - b, a, b)
                for t, fs in enumerate(shapes)
                for b, f in enumerate(fs)
                for a in range(f + 1)
                if a + b <= t
                for x in range(max(0, 2 * cap + 1 + a + 2 * b - 2 * t))
            ]
            origin = [local(c, 0, 0) for c in cols]
            for center, received in ((0, 0), (1, 1), (2, -1)):
                images = [local(c, center, received) for c in cols]
                rows = sorted({d for poly in images + origin for d in poly if d[0] + 2 * d[1] < m})
                for p in (2, 3, 5, 101):
                    # Translation preserves the entire nested source space.
                    mat = [[poly.get(d, 0) for poly in images] for d in rows]
                    at_zero = [[poly.get(d, 0) for poly in origin] for d in rows]
                    r, _ = kernel(mat, len(cols), p)
                    rz, _ = kernel(at_zero, len(cols), p)
                    assert r == rz
                    # Direct sums use both source total degree and displacement.
                    split_rank = 0
                    for t in range(cap + 1):
                        grade_rows = [d for d in rows if sum(d[1:]) == t]
                        rt, _ = kernel(
                            [[poly.get(d, 0) for poly in images] for d in grade_rows], len(cols), p
                        )
                        ro, _ = kernel(
                            [[poly.get(d, 0) for poly in origin] for d in grade_rows], len(cols), p
                        )
                        assert rt == ro
                        split_rank += ro
                        displacement_sum = 0
                        for z in sorted({2 + d[0] - t - d[3] for d in grade_rows}):
                            block_rows = [d for d in grade_rows if 2 + d[0] - t - d[3] == z]
                            rb, _ = kernel(
                                [[poly.get(d, 0) for poly in origin] for d in block_rows],
                                len(cols),
                                p,
                            )
                            displacement_sum += rb
                        assert displacement_sum == ro
                        for j, c in enumerate(cols):
                            if sum(c[1:]) < t:
                                assert all(images[j].get(d, 0) % p == 0 for d in grade_rows)
                        tests += 1
                    assert split_rank == rz
                    controls += 1
    # Deliberately nonnested: the single source Y0*Y1 has rank zero at the
    # origin for m=1, but rank one at received value 1. Thus origin comparison
    # without support closure is false, even in every tested characteristic.
    for p in (2, 3, 5, 101):
        zero = local((0, 1, 1, 0), 0, 0)
        nonzero = local((0, 1, 1, 0), 0, 1)
        assert all(c % p == 0 for d, c in zero.items() if d[0] + 2 * d[1] < 1)
        assert nonzero[0, 0, 1, 0] % p == 1
    print(
        f"small: {controls} translated full matrices; {tests} grade checks; "
        "4 nonnested boundary counterexamples"
    )


def production(all_ranks):
    from flint import nmod_mat, fmpz_mod_ctx, fmpz_mod_mat

    ranks = []
    tested = bls = full = 0
    for t in range(V + 1):
        total = 0
        for z in range(W + M):
            support, mat, upper, cut = block(t, z, shape(t))
            if t >= 55 or all_ranks:
                rank = nmod_mat(mat, 2305843009213693951).rank() if mat and support else 0
                assert rank == upper, (t, z, rank, upper)
                full += bool(mat and support)
            total += upper
            if t >= 55:
                if mat and support:
                    assert fmpz_mod_mat(mat, fmpz_mod_ctx(BLS)).rank() == upper
                    bls += 1
                for p in (2, 3, 5, 101):
                    exact, _ = kernel(mat, len(support), p)
                    assert exact <= upper
                tested += 1
        ranks.append(total)
    assert ranks[55:] == [51, 36, 21, 12, 4, 0]
    arithmetic(ranks)
    lean = (
        Path(__file__).resolve().parents[2]
        / "ArkLib/Research/ProximityGap/Frontier/GradeDependentHalfMca.lean"
    ).read_text()
    for (t, z), (h, i, j, k) in PARENTS.items():
        assert f"| {t}, {z} => some ({h},{i},{j},{k})" in lean
    for (t, z), cut in COVERS.items():
        assert f"| {t}, {z} => {cut}" in lean
    print(
        f"production: {len(PARENTS)} integer parent witnesses; {full} nonempty modular blocks; "
        f"{tested} altered displacement blocks; {bls} nonempty BLS matrices; "
        "all small-characteristic cover inequalities passed"
    )


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--all-ranks", action="store_true")
    args = parser.parse_args()
    small_checks()
    production(args.all_ranks)
    print("PASS. No computational rank is used as a universal proof.")


if __name__ == "__main__":
    main()
