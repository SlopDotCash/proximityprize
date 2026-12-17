#!/usr/bin/env python3
"""Exact nonrectangular interpolation replay, including physical local matrices.

C++ enumerates by grade. Python independently sums parameter intervals using
three arithmetic progressions. The written list comparison is below stronger
current written endpoints; this is not a new prize floor.
"""

from collections import defaultdict
from fractions import Fraction
from itertools import groupby, product
from math import comb, prod
from pathlib import Path
import subprocess
import tempfile

from flint import fmpq_mat, nmod_mat
from probe_third_joint_product_rank import exponents, image_monomial, weight, gain

N = 2**30
P = 52435875175126190479447740508185965837690552500527637822603658699938581184513
BUDGET = P // 2**128
# m,V,W,K,J,u,b; W(t)=min(W,(J-u*t)//b).
PRODUCTION = (540, 963, 435, 194, 2684, 1, 4)
AGREEMENT = 479065605


def positive_sum(c, slope, lo, hi):
    """Sum max(0,c-slope*s) for lo <= s <= hi, with integer endpoints."""
    hi = min(hi, (c - 1) // slope)
    if hi < lo:
        return 0
    size = hi - lo + 1
    return size * c - slope * (lo + hi) * size // 2


def strip(m, a, q, lo, hi):
    """Gain=min(3s,s+2q,a); exact three-piece summation."""
    end1 = min(q, a // 3)
    end2 = max(end1, a - 2 * q)
    return (
        positive_sum(m, 4, lo, min(hi, end1))
        + positive_sum(m - 2 * q, 2, max(lo, end1 + 1), min(hi, end2))
        + positive_sum(m - a, 1, max(lo, end2 + 1), hi)
    )


def ceilings(p):
    m, v, w, k, J, u, b = p
    assert b > 0 and J >= u * v
    return [min(w, (J - u * t) // b) for t in range(v + 1)]


def enumerate_cpp(exe, p):
    raw = subprocess.check_output([str(exe), *map(str, p)], text=True, timeout=120)
    rows = [tuple(map(int, s.split())) for s in raw.splitlines()]
    assert len(rows) == p[1] + 1
    assert [r[1] for r in rows] == ceilings(p)
    assert all(len(r) == 6 for r in rows)
    return rows


def aggregate(rows):
    return tuple(
        sum(row[column] * (row[0] if moment else 1) for row in rows)
        for column, moment in ((3, False), (2, False), (2, True), (5, False), (4, False), (4, True))
    )


def independent(p):
    """Loop over positive jets and constant-ceiling intervals, never total grades."""
    m, v, wmax, K, J, u, b = p
    sums = [0] * 6
    for w, group in groupby(enumerate(ceilings(p)), key=lambda tw: tw[1]):
        ts = [t for t, _ in group]
        left, right = ts[0], ts[-1]
        for l in range(w // 3 + 1):
            for j in range((w - 3 * l) // 2 + 1):
                for i in range(w - 3 * l - 2 * j + 1):
                    x = i + j + l
                    lo, hi = max(0, left - x), right - x
                    if hi < lo:
                        continue
                    z = w - i - 2 * j - 3 * l
                    a0 = min(3 * z, z + i + j, (6 * z + 3 * i) // 4)
                    count = hi - lo + 1
                    moment = (2 * x + lo + hi) * count // 2
                    rank0 = strip(m, a0, m + w + v, lo, hi)
                    sums[3] += rank0
                    sums[4] += count
                    sums[5] += moment
                    if j + l > K:
                        continue
                    q = K - j - l
                    a = min(a0, z + 2 * q, z + q + i // 2)
                    sums[0] += strip(m, a, q, lo, hi)
                    sums[1] += count
                    sums[2] += moment
    return tuple(sums)


def direct(p):
    m, v, _, K, *_ = p
    out = []
    for t, w in enumerate(ceilings(p)):
        C = R = Ct = Rt = 0
        for s, i, j, l in exponents(t):
            z = w - i - 2 * j - 3 * l
            if z < 0:
                continue
            Ct += 1
            Rt += max(0, m - s - min(3 * s, 3 * z, z + i + j, (6 * z + 3 * i) // 4))
            if j + l <= K:
                C += 1
                R += max(0, m - s - gain(s, i, j, z, K - j - l))
        out.append((t, w, C, R, Ct, Rt))
    return out


def physical_columns(m, V, W, K, x=0, y=0):
    """Expand (x+T)^a (y+T(V-TB+T²C-T³E))^s V^i B^j C^l.

    The signed E convention is an invertible coordinate change. Read T^r for r<m.
    """
    columns = []
    for t in range(V + 1):
        for e in exponents(t):
            if weight(e) > W[t] or e[2] + e[3] > K[t]:
                continue
            s, i, j, l = e
            for a in range(m):
                col = defaultdict(int)
                for h in range(a + 1):
                    ca = comb(a, h) * x ** (a - h)
                    for r in range(s + 1):
                        cb = comb(s, r) * y ** (s - r)
                        ep = (r, i, j, l)
                        for f, c in image_monomial(ep).items():
                            power = h + sum(ep) - weight(ep) + weight(f)
                            assert power >= 0
                            if power < m:
                                col[(power,) + f] += ca * cb * c
                columns.append({a: c for a, c in col.items() if c})
    return columns


def matrix_ranks(columns):
    rows = sorted(set().union(*(set(c) for c in columns))) if columns else []
    if not rows or not columns:
        return (0, 0, 0, 0)
    matrix = [[c.get(r, 0) for c in columns] for r in rows]
    return (fmpq_mat(matrix).rank(), *(nmod_mat(matrix, p).rank() for p in (2, 3, 65537)))


def local_bound(m, V, W, K):
    return sum(
        max(0, m - e[0] - gain(*e[:3], W[t] - weight(e), K[t] - e[2] - e[3]))
        for t in range(V + 1)
        for e in exponents(t)
        if weight(e) <= W[t] and e[2] + e[3] <= K[t]
    )


def small_checks(exe):
    for m, a, q, lo, hi in product(range(6), range(7), range(4), range(4), range(7)):
        assert strip(m, a, q, lo, hi) == sum(
            max(0, m - s - min(3 * s, s + 2 * q, a)) for s in range(lo, hi + 1)
        )
    cases = 0
    for m, v, w, K, u in product((0, 2, 5), (0, 3, 6), (0, 4, 8), (0, 1, 3), (0, 1)):
        p = (m, v, w, K, 2 * w + u * v, u, 2)
        rows = enumerate_cpp(exe, p)
        assert rows == direct(p)
        assert aggregate(rows) == independent(p)
        cases += 1
    matrices = 0
    for m, v, w, k in product((0, 2, 4), (0, 2, 3), (0, 3, 6), (0, 1, 2)):
        W = [max(0, w - t // 2) for t in range(v + 1)]
        K = [max(0, k - t // 2) for t in range(v + 1)]
        bound = local_bound(m, v, W, K)
        for x, y in ((0, 0), (1, 1)):
            ranks = matrix_ranks(physical_columns(m, v, W, K, x, y))
            assert all(r <= bound for r in ranks), (m, v, W, K, x, y, ranks, bound)
            matrices += 4
    # Unrestricted product gains cannot simply be summed on a joint-capped set.
    assert local_bound(3, 1, [3, 3], [0, 0]) == 7
    assert matrix_ranks(physical_columns(3, 1, [3, 3], [0, 0])) == (7,) * 4
    # The omitted-joint-slack calculation gives only six in this same example.
    assert (
        sum(
            max(
                0,
                3
                - e[0]
                - min(
                    3 * e[0],
                    3 * (3 - weight(e)),
                    3 - weight(e) + e[1] + e[2],
                    (6 * (3 - weight(e)) + 3 * e[1]) // 4,
                ),
            )
            for t in range(2)
            for e in exponents(t)
            if weight(e) <= 3 and e[2] + e[3] == 0
        )
        == 6
    )
    # Dropping antitonicity is genuinely false, even with a constant joint cap.
    assert local_bound(2, 2, [0, 0, 2], [0, 0, 0]) == 5
    assert matrix_ranks(physical_columns(2, 2, [0, 0, 2], [0, 0, 0], 0, 1)) == (6,) * 4
    print(
        "PASS: 4704 progression cases;",
        cases,
        "independent grade enumerations;",
        matrices,
        "physical ranks over Q,F2,F3,F65537",
    )


def charge(k, A, v, cap, J, u, b):
    delta = max(0, J - u - 3 * b)
    cost = max(u, b + 2 * delta)
    M = prod(u + b * i for i in range(4))
    R = Fraction(k * N * cost, A)
    d2 = 2 * cap * v
    d1 = 2 * d2 * d2
    d0 = 2 * d1 * d1
    price = (
        J * R**3 / M
        + d2 * Fraction(k * N * max(1, 2 * (d2 - 1)), A) ** 2
        + d1 * Fraction(k * N * max(1, 2 * (d1 - 1)), A)
        + d0
    )
    assert u > 0 and u + 3 * b <= k - 1 and u <= b + delta and M <= R
    assert max(k - 1, d2, d1, d0) < P
    return price


def production(exe):
    p = PRODUCTION
    m, v, w, cap, J, u, b = p
    rows = enumerate_cpp(exe, p)
    totals = aggregate(rows)
    other = independent(p)
    assert totals == other
    assert totals == (
        172043853293,
        1782996148,
        1030125725397,
        172689202565,
        1789679889,
        1034040844067,
    )
    assert all(u * t + b * w <= J for t, w in enumerate(ceilings(p)))
    assert all(x >= y for x, y in zip(ceilings(p), ceilings(p)[1:]))
    assert all(w < 3 * (min(p[2] // 3, cap) + 1) for w in ceilings(p))
    R, C, T, Rt, Ct, Tt = totals
    k, A = N // 4, AGREEMENT
    assert 2 <= k <= A <= N
    source = m * A * C - (k - 1) * T
    assert m * A > (k - 1) * v
    assert N * R < source <= N * R + m * C
    least = (N * R + (k - 1) * T) // (m * C) + 1
    assert least == A
    price = charge(k, A, v, min(w // 3, cap), J, u, b)
    assert price <= BUDGET
    assert -(-price.numerator // price.denominator) == 152699483191971581383687598702473327712
    # A valid old bound enlarges the source to omit K. Summing the old gain only
    # over capped columns would NOT be a valid triangular rank comparison.
    old_same_source = (N * Rt + (k - 1) * T) // (m * C) + 1
    old_full_source = (N * Rt + (k - 1) * Tt) // (m * Ct) + 1
    assert A < old_full_source < old_same_source
    assert len(set(ceilings(p))) > 1
    print("production", p, "agreement", A)
    print("rank,count,moment; triangular rank,count,moment:", totals)
    print("source", source, "strict surplus", source - N * R)
    print("ceil charge", -(-price.numerator // price.denominator), "budget", BUDGET)
    print(
        "triangular minimum agreement: same capped source",
        old_same_source,
        "; full source",
        old_full_source,
    )
    print("safe errors", N - A, "first failure", N - A + 1)
    print(
        "comparison: prospective/formal 594658991; stronger written 599662225; NO new written record"
    )


def main():
    if not __debug__:
        raise RuntimeError("assertions must remain enabled")
    root = Path(__file__).resolve().parents[2]
    with tempfile.TemporaryDirectory(prefix="third-joint-grade-", dir="/tmp") as tmp:
        exe = Path(tmp) / "count"
        subprocess.run(
            [
                "g++",
                "-std=c++17",
                "-O3",
                "-Wall",
                "-Wextra",
                "-Werror",
                str(root / "scripts/probes/third_joint_grade_count.cpp"),
                "-o",
                str(exe),
            ],
            check=True,
        )
        small_checks(exe)
        production(exe)


if __name__ == "__main__":
    main()
