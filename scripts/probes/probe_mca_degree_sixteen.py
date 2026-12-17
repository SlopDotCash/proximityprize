#!/usr/bin/env python3
"""Exact replay of mca-degree-sixteen.md using the partial restoration proof."""

import argparse
import re
from fractions import Fraction
from math import ceil
from pathlib import Path

import probe_mca_partial_restoration as prior
from probe_mca_full_variations import B, D, dot, dp, k, n, records

if not __debug__:
    raise RuntimeError("The arithmetic kernels require enabled assertions.")

A = 728881595
H = 5118
P = (H, 157, 67, 198, 37, 61)
RESERVE = 1238539323830046917141779910217477094


def configure():
    """Use a fresh process so no cached population belongs to a prior marking."""
    assert prior.A == 728885000 and not prior.raw.cache_info().currsize
    prior.A = A
    prior.H = H
    prior.P = P
    prior.gamma = A - D
    prior.tau = Fraction(n * k, A)
    prior.c2 = 3 * prior.tau**2 + 2 * prior.tau + 1
    prior.small_rows = [
        (hh, 572 if i == 3 else w, h, d, e, (H if b[0] == 5088 else b[0], *b[1:]))
        for i, (hh, w, h, d, e, b) in enumerate(prior.small_rows)
    ]
    prior.profiles[6] = (5, 16, 16, 0, 11129, 89500000, 15120, 7641, 2330, 0)
    prior.profiles[9] = (6, 16, 16, 0, 6192, 6880000, 8384, 3818, 1159, 0)
    prior.adjustments.update({6: (16, 0), 9: (1, 0)})


def terminal():
    shapes = set()
    totals = []
    expected = [
        22145,
        96628,
        161006,
        16429,
        94203,
        142777,
        12085,
        79124,
        99795,
        3405,
        20181,
        6152,
        354636,
    ]
    for i, profile in enumerate(prior.profiles):
        w, lo, hi = profile[:3]
        for d in range(lo, hi + 1):
            assert (w, d) not in shapes
            shapes.add((w, d))
        slope, intercept = prior.adjustments.get(i, (0, 0))
        data = list(
            records(*profile, marks=A, theta_drop=slope, intercept_drop=intercept)
        )
        assert all(r[-2] > 0 and r[-1] > 0 for r in data)
        worst = min(data, key=lambda r: Fraction(r[-2], r[-1]))
        x, y = worst[-2:]
        assert x // y == expected[i] - 3405
        totals.append(len(data))
        print("terminal", i, len(data), worst[:5], x, y, x // y, flush=True)
        if i == 9:
            assert worst[:5] == (6, 16, 2, 0, 16)
            assert 0 < x < y
            print("one fewer agreement", x - y)
    assert shapes == {
        (w, d) for w in range(3, 9) for d in range((w + 2) // 3, 28 if w < 7 else 12)
    }
    assert sum(totals) == 41820
    print("comparisons", sum(totals), flush=True)


def costs():
    # One primary height is sufficient. Its predecessor fails this interpolation.
    sums = dp.costs(67, 18, 37, 30, 61, m=116, V=157, Fcap=198)

    def primary(h):
        N, J, R = [(h + 1) * a - b for a, b in zip(*sums, strict=True)]
        return N, J, R, 116 * A * N - D * J - n * R

    assert (116 * A - 1) // D == 157 and primary(H - 1)[-1] < 0
    assert primary(H)[-1] == 56936998982698
    print("primary and one lower", primary(H), primary(H - 1))

    # Keep the comparison data for a check against every Lean numerical input.
    dimensions = []
    inherited = prior.auxiliary

    def collect(shape, h, d, e, skip=0):
        U, order = inherited(shape, h, d, e, skip)
        m, a, w, l, u = shape
        v = (m * A - 1) // D
        N, J = dp.br.moments(a, v, w, l, u, 171 * m // 100)
        R = dp.br.rank(m, a, v, w, l, u, 171 * m // 100)
        loss = sum(
            dp.debt(
                a - i * h,
                (m * A - 1 - i * d * D - (i - skip - 1) * (A - D)) // D,
                w - i * e,
                l - i,
                171 * m // 100 - i * max(d, 2 * ((e + 2) // 3)),
            )
            for i in range(skip + 1, min(a // h, v // d, w // e, l) + 1)
        )
        dimensions.append((N, J, R, m, order, loss))
        return U, order

    prior.auxiliary = collect
    try:
        mx = prior.pool()
        groups = list(prior.groups())
    finally:
        prior.auxiliary = inherited
    assert len(dimensions) == 20 and RESERVE <= mx[2] < RESERVE + 1
    tail = list(prior.ends())
    frozen = prior.p.frozen(A)
    fees = [(w, cost) for w, indices, cost in tail if len(indices) <= 1]
    assert len(fees) == 14
    totals = []
    prefixes = []
    for (lo, hi), b, prices, cap in groups:
        rows = []
        before = 0
        for e in range(lo, hi + 1):
            for t, pr in enumerate(prices):
                base = (
                    1000 * H
                    + frozen
                    + dot(P[:2], mx[:2])
                    + sum(
                        z * max(x - y, 0)
                        for z, x, y in zip(cap, pr[:2], mx[:2], strict=True)
                    )
                    + e * pr[2]
                    + dot(b[3:], pr[3:])
                )
                before = max(before, ceil(base + (67 - e) * mx[2]))
                for w, indices, fee in tail:
                    if e + w <= 67:
                        rows.append(
                            (ceil(base + (67 - e - w) * mx[2]) + fee, e, t, indices)
                        )
        totals.extend(rows)
        prefixes.append((lo, hi, before))
        print("group", lo, hi, cap, before, len(rows), max(rows))
    assert len(totals) == 2279 and max(totals) == (
        153743555235005277499657526756578529326,
        59,
        0,
        (9,),
    )
    assert B - max(totals)[0] == 351632386953378929164627770322995159
    assert n - A + 1 == 344860230
    print("all", len(totals), max(totals), B - max(totals)[0])

    lean = (
        Path(__file__).resolve().parents[2]
        / "ArkLib/Research/ProximityGap/Frontier/McaDegreeSixteen.lean"
    )
    source = lean.read_text()

    def table(name, end, width):
        data = source.split(f"def {name} ", 1)[1].split(":=", 1)[1].split(end, 1)[0]
        numbers = [int(x) for x in re.findall(r"\d+", data)]
        assert len(numbers) % width == 0
        return [tuple(numbers[j : j + width]) for j in range(0, len(numbers), width)]

    assert table("primaryData", "\n\n", 4) == [primary(H)]
    assert table("dimensions", "\n\n", 6) == dimensions
    assert table("prefixes", "\n\n", 3) == prefixes
    assert table("fees", "\n\n", 2) == fees
    assert table("reserve", "\n", 1) == [(RESERVE,)]
    assert table("marks", "\n", 1) == [(A,)]
    print(
        "matched Lean primary, 20 dimensions, 14 prefixes, 14 fees, reserve and marks"
    )


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__, allow_abbrev=False)
    parser.add_argument("--only", choices=("costs", "terminal"))
    options = parser.parse_args()
    configure()
    if options.only != "terminal":
        costs()
    if options.only != "costs":
        terminal()
