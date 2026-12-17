#!/usr/bin/env python3
"""Exact quarter-rate comparison for pp26-fourth.md, including all inherited rounds."""

import argparse
from concurrent.futures import ProcessPoolExecutor
from fractions import Fraction as F
from functools import cache
from math import ceil
from unittest.mock import patch

if not __debug__:
    raise SystemExit("Run without -O or -OO to keep verification enabled.")

import probe_mca_quarter_mixed as old
from probe_mca_capped_rank import brion

D, k, n, H, q = old.D, old.k, old.n, old.H, old.q
A = 485638820
GAIN = old.A - A
EXCESS, OUTSIDE = 2400000, 3000000
HIGH = 2 * (D + EXCESS + OUTSIDE)
# m, slope, V, W, L, U, K, M, X, actual positive-jet degree (0 = omit X).
BASE = (old.m, old.I, old.V, old.W, old.L, old.U, old.K, old.M, None, 0)
SHIFT = (old.m, 44000, *BASE[2:])
TWO = (old.m, 46275, *BASE[2:8], 810000, 2)
THREE = (1800000, 83404, 3177000, 1541880, 444150, 888300, 730800, 1500120, 1465200, 3)
PROFILES = BASE, SHIFT, TWO, THREE


@cache
def sizes(W, L, V, H, U, K, M, X, key=101):
    """Global monomials and first jet moment. Last variable marks a jet factor."""
    box = [(0, W), (0, W // 2), (0, L), (0, V), (0, H)]
    rows = [
        ((1, 2, 3, 0, 0, 0), W),
        ((1, 1, 1, 1, 1, 0), H),
        ((1, 1, 1, 1, 0, 0), V),
        ((0, 1, 2, 0, 0, 0), U),
        ((0, 1, 1, 0, 0, 0), K),
        ((0, 2, 3, 0, 0, 0), M),
    ]
    if X is not None:
        rows.append(((1, 1, 1, 0, 0, 0), X))
    return brion(box + [(0, 0)], rows, [], k=key), brion(
        box + [(1, V)], rows + [((-1, -1, -1, -1, 0, 1), 0)], [], k=key
    )


@cache
def rank(order, W, L, V, H, U, K, M, X, key=101):
    """Count r = 1,...,order-s, subtracting those within the corrected gain."""
    if order <= 0:
        return 0
    value = 0
    for b in range(min(2, L + 1)):
        # Coordinates are i, j, (ell-b)/2, s, r, scalar exponent.
        box = [(0, W), (0, W // 2), (0, (L - b) // 2), (0, order - 1), (1, order), (0, H)]
        base = [
            ((1, 2, 3, 0, 0, 0), W),
            ((1, 1, 1, 1, 0, 1), H),
            ((0, 0, 0, 1, 1, 0), order),
            ((0, 1, 2, 0, 0, 0), U),
            ((0, 1, 1, 0, 0, 0), K),
            ((0, 2, 3, 0, 0, 0), M),
        ]
        if V is not None:
            base.append(((1, 1, 1, 1, 0, 0), V))
        e, i, f = (W, -1, -2, -3, 0), (0, 1, 0, 0, 0), (L, 0, 0, -1, 0)
        candidates = [(0, 0, 0, 0, 1), e]
        if X is not None:
            base.append(((1, 1, 1, 0, 0, 0), X))
            candidates.append((X, -1, -1, -1, 0))
        sub = [((0, 1, 3, 0, 1, 0), W)]

        def add(d, *terms):
            rhs, *coeff = map(sum, zip(*terms))
            sub.append((tuple(-x for x in coeff) + (d, 0), rhs))

        add(4, *([e] * 6 + [i] * 3))
        add(3, *([e] * 4 + [i] * 2 + [f]))
        add(1, e, i, f)
        for p in candidates:
            add(1, p, p, p)
            add(1, p, p, f)
        # Each bound on the mixed B has the form d B <= c - y*j - z*ell.
        for d, y, z, c in (
            (1, 2, 4, 2 * U),
            (1, 1, 3, U + L),
            (1, 0, 2, U),
            (1, 2, 2, 2 * K),
            (1, 1, 2, K + L),
            (1, 2, 3, M - (M - 3 * b) % 2),
            (2, 2, 5, M + 2 * L),
            (3, 2, 6, 2 * M),
            (2, 1, 4, M + L),
        ):
            B = (c, 0, -y, -z, 0)
            for p in candidates:
                add(d, *([p] * d), B)
            add(2 * d, *([e, e, i] * d), B)

        def split(rows, b=b):
            return [((x, y, 2 * z, s, r, a), v - b * z) for (x, y, z, s, r, a), v in rows]

        value += brion(box, split(base), split(sub), k=key)
    return value


def critical(profile):
    m, slope, V, W, L, U, K, M, X, mu = profile
    assert H - old.hi >= max(m + 6 * slope + W, V)
    assert 0 < (m + 6 * slope) * A - slope * (13 * D + A) < q.P
    for h in (old.lo, old.hi):

        def caps(j, global_space=False, h=h):
            return (
                W - 4 * j,
                L - j,
                V - 11 * j if global_space else None,
                H - h * j,
                U - 2 * j,
                K - j,
                M - 3 * j,
                X - mu * j if mu else None,
            )

        N, J = sizes(*caps(0, True))
        P, Q = sizes(*caps(1, True))
        gap = N - P
        den = (m + 5 * slope) * gap
        assert P > slope * gap > 0
        beta = F(P - slope * gap, den)
        if profile == BASE:
            assert beta >= F(1, 500)
        vals = []
        for g in range(6 + ceil(F(m, slope)) + 1):
            t = m + (6 - g) * slope
            R, S = rank(t, *caps(0)), rank(t - g, *caps(1))
            assert R >= S >= 0
            if g in (6, 7):
                for j, r in enumerate([R, S]):
                    assert rank(t - g * j, *caps(j), key=103) == r
                    if not mu:
                        assert old.local(t - g * j, *caps(j)[:-1]) == r
            net = gap * (m * old.A + slope * (5 * old.A - 10 * D))
            net += P * 11 * D - D * (J - Q) - n * (R - S)
            vals.append(F(net, den))
        assert R == S == 0
        away = min(x for g, x in enumerate(vals) if g not in (6, 7))
        print(
            "critical",
            h,
            "slope",
            slope,
            "mu",
            mu,
            "orders",
            len(vals),
            "floors",
            *(x // 1 for x in (vals[6], vals[7], away)),
            "beta",
            beta,
            flush=True,
        )
        if profile == BASE:
            assert min(vals) > 0 and away >= 1700000
        elif profile == SHIFT:
            assert vals[6] >= 468000 and vals[7] >= -431000 and away >= 381000
        else:
            assert min(vals) > GAIN
            if profile == THREE and h == old.lo:
                assert vals[7] < GAIN + 1
                print("limiting margin at new A", vals[7] - GAIN, flush=True)


def force():
    assert EXCESS > 500 * GAIN and OUTSIDE * 1700000 > n * GAIN
    assert 468000 * n - 899000 * HIGH - 87000 * OUTSIDE > n * GAIN
    good = n - OUTSIDE
    assert 7 * D + EXCESS < 8 * D
    assert 3 * D + EXCESS < good and 7 * D + EXCESS < 2 * good
    assert 7 * D + EXCESS - good <= 3 * D + EXCESS + OUTSIDE
    assert 3 * D + EXCESS + OUTSIDE - HIGH < D
    assert A - OUTSIDE > D + EXCESS + OUTSIDE
    assert good - (EXCESS + OUTSIDE) >= k
    assert n + old.hi * k < 10**12
    print("elimination", EXCESS, OUTSIDE, HIGH, "joint exception", n + old.hi * k)


def rest():
    for idx, mix in [(0, 49), (2, 112)]:
        name, order, w, ell, h, u, tests = old.uniform[idx]
        v = (order * A - 1) // D
        N, J = old.sizes(w, ell, v, h, u, w, mix)
        assert N == old.pop(w, ell, v, h, u, mix)
        R = old.local(order, w, ell, None, h, u, w, mix)
        net = N * order * A - D * J - n * R
        losses = [0]
        for x, y, z, t in tests:
            cost = 0
            for j in range(1, min(h // x, w // z, ell, u // 2, mix // 3) + 1):
                v1 = min(v - j * y, (order * A - 1 - j * t * D - (j - 1) * (A - D)) // D)
                if v1 < 0:
                    break
                cost += (A - D) * old.pop(w - j * z, ell - j, v1, h - j * x, u - 2 * j, mix - 3 * j)
            losses.append(cost)
        assert net > max(losses)
        print(name, "floor", (net - max(losses)) // (order * N), flush=True)
    q.checks(A, [old.uniform[j] for j in (1, 3, 4, 5)])
    for j, row in enumerate(old.rows):
        if j not in (5, 6):
            q.check_row(j, *row, A=A)
    joint = {**q.joint, 5: (old.K, 1), 6: (old.K, 1)}
    W = max(row[3] for row in PROFILES)
    V = max(row[2] for row in PROFILES)
    L = max(row[4] for row in PROFILES)
    # All four rows fit this common price after clearing. The unchanged IDs
    # in the coverage traversal only specify applicability.
    with patch.multiple(old, A=A, W=W, V=V, L=L):
        fee = old.fee(old.rows[5])
        assert fee > n + old.hi * k
        total = q.coverage(
            A, old.uniform, old.rows, joint, degree8=220, cleared={5: old.fee, 6: old.fee}
        )
    assert total == 153514922546966462250947640188543845135 <= q.B


if __name__ == "__main__":
    cli = argparse.ArgumentParser(description=__doc__, allow_abbrev=False)
    cli.add_argument("--workers", default=1, type=int)
    args = cli.parse_args()
    force()
    rest()
    if args.workers == 1:
        for row in PROFILES:
            critical(row)
    else:
        with ProcessPoolExecutor(args.workers) as pool:
            list(pool.map(critical, PROFILES))
    print("quarter MCA agreements, safe, first failure lower bound", A, n - A, n - A + 1)
