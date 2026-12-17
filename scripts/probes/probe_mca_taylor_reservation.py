"""Verify the smaller interpolation spaces and disjoint index charges at half rate.

Run with Python assertions enabled, as required by the underlying rank routines.
"""

import argparse
import re
from pathlib import Path
from fractions import Fraction as Q
from itertools import combinations_with_replacement
from math import ceil

import probe_mca_full_variations as original
from probe_mca_full_variations import B, D, dp, f, n, profiles, records

A = 728956929
H = 6516
GAMMA = A - D
FACTOR = Q(original.A, A) ** 2
EXTRA = 61 * 10**35
CAP = 154 * 10**36


def primary():
    assert (108 * A - 1) // D == 146
    sums = dp.costs(62, 17, 34, 28, 57, m=108, V=146, Fcap=184)
    N, J, R = ((H + 1) * a - b for a, b in zip(*sums, strict=True))
    net = 108 * A * N - D * J - n * R
    assert net > 0 and dp.height(0, A)[0] == H
    print("primary", N, J, R, net, flush=True)


def recover(hh, h, d, e, mu):
    """Tighten the X weight before imposing contact and at every division."""
    a, w, lcap, cut = 4000 * hh, 2280, 600, 6840
    top = 4000 * A - (mu - 1) * GAMMA
    v = (top - 1) // D
    caps = a, v, w, lcap, None, cut
    N, J = dp.br.moments(*caps)
    R = dp.br.rank(4000, *caps)
    assert N == dp.debt(a, v, w, lcap, cut) and 0 < v <= 5431
    spent = 0
    for i in range(1, min(a // h, v // d, w // e, lcap) + 1):
        y = (top - 1 - i * d * D - (i - 1) * GAMMA) // D
        slot = (a - i * h, y, w - i * e, lcap - i, cut - i * max(d, 2 * ((e + 2) // 3)))
        pop = dp.debt(*slot)
        assert pop >= 0
        if i == 1:
            assert pop == dp.br.moments(*slot[:4], None, slot[-1])[0]
        spent += pop
    net = top * N - D * J - n * R - GAMMA * spent
    assert net > 0
    print("recover", mu, v, N, J, R, spent, net, flush=True)
    # A common containing body for geometric charges.
    return (a, 5431, w, cut, (w + lcap) // 2, w), (mu, v, N, J, R, spent)


def shifted(profile, row):
    w, d, ell, g, h, N, J, K, T, u = row[:10]
    margin, slope = row[-2:]
    if w == 6 and d == 16:
        _, _, _, nt, _, a, v, z, lcap, cut = profile
        assert not nt and cut == g == 0
        r, b, R, S = row[10:14]
        q = b + 4 - u * r
        P = (a, v, z, lcap, 0)
        inner = (a - h, v - d, z - w, lcap - ell, 0)
        M = N - K
        rr = f(P, q)
        ss = f(inner, q - r)
        assert q > r and b + 4 > u
        margin += M * 4 * original.A - n * ((rr - R) - (ss - S))
        slope += M * 4
        assert margin == M * ((b + 4) * original.A - u * (original.A - D)) + (
            K - u * M
        ) * d * D - D * (J - T) - n * (rr - ss)
    return margin - (original.A - A) * slope, slope


def terminal():
    minima = []
    count = 0
    worst = None
    for p in profiles:
        values = []
        for row in records(*p):
            num, den = shifted(p, row)
            assert num > 0 and den > 0
            values.append(num // den)
            if worst is None or num * worst[1] < den * worst[0]:
                worst = (num, den, row[:5])
        count += len(values)
        minima.append(min(values))
        print("terminal", *p[:3], len(values), min(values), flush=True)
    print("comparisons", count, "margins", minima, "worst", worst)
    assert count == 41820 and min(minima) == 0
    assert worst == (13958060102835786206, 15384739686949246320, (6, 16, 1, 0, 16))
    assert worst[0] - worst[1] == -1426679584113460114


def above(row, scale=FACTOR):
    assert min(row) >= 0
    return tuple(ceil(scale * x) for x in row)


def compare_tables(path, dimensions, prices, pool, frozen, fees):
    """Check every row of the five literal tables used by the Lean client."""
    text = path.read_text()

    def compare(name, table):
        body = (
            text.split("def " + name + " :", 1)[1].split(":=", 1)[1].split("\n\n", 1)[0]
        )
        actual = [int(x) for x in re.findall(r"\d+", body)]
        expected = [x for row in table for x in row]
        assert actual == expected, (name, actual, expected)
        return len(actual)

    entries = compare("rows", dimensions) + compare("prices", prices)
    entries += compare("pool", [pool]) + compare("frozen", [(frozen,)])
    entries += compare(
        "slots", [(0, 0), *((p[0], fee) for p, fee in zip(profiles, fees, strict=True))]
    )
    assert entries == 146
    print("Lean table entries", entries, flush=True)


def solve(lean=None):
    primary()
    dimensions = []
    prices = []
    assert original.A == 728960000 and original.H == 6469 and original.k == D + 1
    for i, (hh, h, d, e, mu, b) in enumerate(original.tests):
        U, record = recover(hh, h, d, e, mu)
        dimensions.append(record)
        if b[0] == original.H:
            b = (H, *b[1:])
        p = original.unit(b, U, mu, i >= 4)
        # Round the first three prices separately, the last three together.
        packed = (
            *above(p[:3]),
            ceil(FACTOR * dp.dot(p[3:], b[3:])) if len(b) > 3 else 0,
        )
        assert min(p) > 0
        prices.append(packed)
        print("price", i + 1, *packed, flush=True)
    low = above(original.lower(), FACTOR * Q(H - 146, original.H - 146))
    r = original.maximum(low, *(p[:3] for p in prices[:6]))
    assert all(p[3] == 0 for p in prices[:6])
    frozen = ceil(FACTOR * original.frozen())
    fees = above([original.fee(*p) for p in profiles])
    print("pool", *r, "frozen", frozen)
    print("fees", *fees, flush=True)
    if lean is not None:
        compare_tables(lean, dimensions, prices, r, frozen, fees)
    rows = []
    for e, offset in [(0, 0)] + [(e, o) for e in range(32, 63) for o in (0, 3)]:
        if e:
            i = 6 if e <= 53 else 7 if e <= 58 else 8
            p = prices[i + offset]
        else:
            p = (0, 0, 0, 0)
        prefix = (
            1000 * H
            + H * max(r[0], p[0])
            + 146 * max(r[1], p[1])
            + e * p[2]
            + p[3]
            + frozen
        )
        envelope = prefix + (62 - e) * r[2] + (EXTRA if e <= 56 else 0)
        assert envelope <= CAP
        for t in range(3):
            for inds in combinations_with_replacement(range(len(fees)), t):
                z = sum(profiles[j][0] for j in inds)
                if z > min(8, 62 - e):
                    continue
                charge = prefix + (62 - e - z) * r[2] + sum(fees[j] for j in inds)
                assert charge <= envelope
                rows.append((charge, e, inds, offset))
    for a, b in [(0, 0), (32, 53), (54, 58), (59, 62)]:
        bucket = [z for z in rows if a <= z[1] <= b]
        print("cases", a, b, len(bucket), max(bucket))
    print("maximum", max(rows), "slack", B - max(rows)[0])
    assert len(rows) == 1269 and CAP <= B
    assert max(rows) == (153848962542399330386999820202074443237, 59, (), 0)
    assert n + 1 - A == 344784896
    print("safe", n - A, "first failure floor", n + 1 - A, flush=True)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--only", choices=("prices", "terminal"))
    parser.add_argument("--check-lean", type=Path)
    args = parser.parse_args()
    if args.only == "terminal" and args.check_lean:
        parser.error("checking Lean tables requires the prices")
    if args.only != "terminal":
        solve(args.check_lean)
    if args.only != "prices":
        terminal()
