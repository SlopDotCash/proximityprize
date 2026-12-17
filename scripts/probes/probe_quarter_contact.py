#!/usr/bin/env python3
"""Exact replay for the quarter-rate weighted contact bound.

See quarter-contact-discriminant.md for the geometric argument. The local
certificates use rational row spans and check reduction in every prime
field of order at least the BLS scalar prime.
"""

import argparse
from collections import defaultdict
from fractions import Fraction as F
from math import ceil, comb
from unittest.mock import patch

if not __debug__:
    raise SystemExit("Run without -O or -OO to keep verification enabled.")

import probe_quarter_mca_reserved as r
from probe_pp26_fourth import BASE, D, H, k, n, old, q, rank, sizes

GAIN = 20350
A = old.A - GAIN
M, I, V, W, L, U, K, MIX = BASE[:8]
LOW, HIGH = 171, 214
SLOPE = 42100
DISCOUNT = 10000


def chart_rows(g, t, omit, *, joint_two=False):
    """Integer substitution matrix, centred at one site in jet grade t."""
    rows = defaultdict(dict)
    indices = [(0, 0), (1, 0), (0, 1)]
    if joint_two:
        indices.append((2, 0))
    for j, ell in indices:
        for i in range(5 - 2 * j - 3 * ell):
            s = t - i - j - ell
            if s < 0 or (i, j, ell) in omit:
                continue
            for a in range(g):
                # T^a (T v - T² b + T³ c - T⁴ e)^s v^i (2b)^j (6c)^ell
                for b in range(s + 1):
                    for c in range(s - b + 1):
                        for e in range(s - b - c + 1):
                            deg = a + s + b + 2 * c + 3 * e
                            if deg >= g:
                                break
                            row = (deg, i + s - b - c - e, j + b, ell + c, e)
                            val = comb(s, b) * comb(s - b, c) * comb(s - b - c, e)
                            rows[row][a, s, i, j, ell] = F(val * (-1) ** (b + e) * 2**j * 6**ell)
    return rows.values()


def reduce_row(data, pivots):
    """Reduce over Q, verifying each required division survives reduction."""
    while data:
        p = min(data)
        if p not in pivots:
            break
        z = data[p]
        for col, x in pivots[p].items():
            v = data.get(col, 0) - x * z
            if v:
                data[col] = v
            else:
                data.pop(col, None)
    return data


def local_certificate(g, target, omit, lower):
    count = 0
    for s in range(g):
        pivots = {}
        for row in chart_rows(g, s + sum(target), omit):
            if reduce_row(row, pivots):
                p = min(row)
                z = row[p]
                assert 0 < abs(z.numerator) < q.P and z.denominator < q.P
                pivots[p] = {c: x / z for c, x in row.items()}
        for a in range(g):
            if s < lower(a):
                assert not reduce_row({(a, s, *target): F(1)}, pivots)
                count += 1
    return count


def local():
    fourth, second, third = (4, 0, 0), (2, 1, 0), (1, 0, 1)
    print("order four", local_certificate(4, fourth, set(), lambda a: 4 - 4 * a))
    for g in (6, 7):
        print(
            "local",
            g,
            local_certificate(g, fourth, set(), lambda a: g - 4 * a),
            local_certificate(g, second, {fourth}, lambda a: g - 2 * a),
            local_certificate(
                g, third, {fourth, second}, lambda a: max(g - 2 * a, F(3 * g - 2 - 4 * a, 3))
            ),
            flush=True,
        )


def critical(slope, h):
    def caps(j, glob):
        return (
            W - 4 * j,
            L - j,
            V - 11 * j if glob else None,
            H - h * j,
            U - 2 * j,
            K - j,
            MIX - 3 * j,
        )

    assert H - HIGH > max(V, M + 6 * slope + W)
    assert 0 < (M + 6 * slope - DISCOUNT) * A - slope * (13 * D + A)
    assert (M + 6 * slope) * A < q.P
    assert 11 * D >= D + 3 * A
    N, J = old.sizes(*caps(0, True))
    P, Q = old.sizes(*caps(1, True))
    for j, result in enumerate(((N, J), (P, Q))):
        assert sizes(*caps(j, True), None, key=103) == result
    gap = N - P
    den = (M + 5 * slope) * gap
    assert P > slope * gap > 0
    beta = F(P - slope * gap, den)
    net = gap * (M * old.A + slope * (5 * old.A - 10 * D)) + 11 * D * P - D * (J - Q)

    def value(g, discount=0):
        order = M + (6 - g) * slope - discount
        a, b = (old.local(order - g * j, *caps(j, False)) for j in range(2))
        assert a >= b >= 0
        if g in (6, 7):
            for j, result in enumerate((a, b)):
                assert rank(order - g * j, *caps(j, False), None, key=103) == result
        if order <= 0:
            assert a == b == 0
        return F(net - n * (a - b), den)

    values = [value(g) for g in range(7 + ceil(F(M, slope)))]
    away = min(values[:6] + values[8:])
    if slope == I:
        assert min(values) > 0 and beta >= F(1, 500) and away > 1700000
        gain = min(value(g, DISCOUNT) - values[g] for g in (6, 7))
        assert gain > 3800000
        print(
            "base",
            h,
            "6,7,other,discount",
            *(v // 1 for v in (values[6], values[7], away, gain)),
            flush=True,
        )
    else:
        assert slope == SLOPE
        small, mid, large = min(values[:4]), min(values[4:7]), min(values[7:])
        assert small > 16000000 and mid > 873000 and large > -806000
        assert n * beta > 5900000
        print(
            "shift",
            h,
            "low,mid,high,n*beta",
            *(v // 1 for v in (small, mid, large, n * beta)),
            flush=True,
        )


def arithmetic():
    # Base forces E = delta - 11D < 17 million and o < 21 million.
    assert GAIN <= 33000
    E, o = 17000000, 21000000
    assert 500 * GAIN < E and n * GAIN < o * 1700000
    # Shift forces b > 2(D+actual E+actual count below four).
    jump = 873000 + 806000
    assert (873000 - GAIN) * n > 2 * jump * D
    assert 5900000 > 2 * jump and 16000000 - 873000 > 2 * jump
    assert n == 4 * D + 4 and E + o < D
    assert 7 * D + E < 2 * (n - o) and 3 * D + E < n - o
    assert 3 * D + E + o - 2 * (D + E + o) < D
    assert A - o > D + E + o and n - o - (E + o) >= k
    # Total scores on G exceed the nonlinear bounds.
    assert 4 * D * (6 * (n - o) + 2 * D - o) > 3 * (8 * D + E) * n
    assert 8 * D * (16 * (n - o) + 6 * D - 3 * o) > 15 * (9 * D + E) * n
    # A rational factor covers > (5/8)r n sites. Pay at most rD lost hits.
    assert F(5, 8) * 3800000 > F(DISCOUNT * D, M + 5 * I) + GAIN
    print("forcing, density and local discounts passed", flush=True)


def inherited(audit=False):
    uni = list(old.uniform)
    uni[1] = (*uni[1][:4], 2279, *uni[1][5:])
    uni[4] = ("Short", 60000, 49530, 13440, 840000, 26880, uni[4][-1])
    uni[5] = ("Tall", 18300, 14320, 4201, 44500000, 8402, uni[5][-1])
    uni[2] = (*uni[2][:4], 4065, *uni[2][5:])
    aux = tuple(
        (h, (m * A - 1) // D, w)
        for name, m, w, ell, h, u, tests in uni
        if name in ("Bridge", "Early", "Middle")
    )
    rows = list(old.rows)
    # Direct coverage reaches h=190 for degrees 9 and 10.
    # Reuse 3 in slot 2 so that all other case numbers stay unchanged.
    rows[2] = rows[3]
    rows[5] = rows[6] = (4, 11, 11, LOW, HIGH, 11, 14, W, L, H, U, V, I, 6)
    joint = {**q.joint, 5: (K, 1), 6: (K, 1)}
    with patch.multiple(
        r, A=A, UNIFORM=tuple(uni), AUX=aux, ROWS=rows, JOINT=joint, H=H, V=V, W=W, L=L
    ):
        r.exceptional.cache_clear()
        r.prefix.cache_clear()
        try:
            assert (r.LO, r.HI) == (LOW, HIGH)
            assert aux == ((2279, 144, 62), (4065, 271, 117), (180000, 2713, 1170))
            assert q.g0 == (uni[0][4], (uni[0][1] * A - 1) // D, uni[0][2])
            assert all(x <= y for x, y in zip(q.g0, aux[0], strict=True))
            assert uni[0][3] <= uni[1][3] and uni[0][5] <= uni[1][5]
            if audit:
                import probe_quarter_mca_reserved_checks as other

                other.accounting()
                other.cleared_degree()
                return
            r.uniform_checks()
            orders = sum(
                q.check_row(j, *row, A=A, joint=joint)
                for j, row in enumerate(rows)
                if j not in (2, 5, 6)
            )
            print("signed orders", orders, flush=True)
            assert r.cleared_fee() > n + k * HIGH
            best = r.coverage()
            assert best == (154077189415266988643953979774239415639, (241, 7, 4))
            # Identity labels and the auxiliary cut can both occur.
            combined = best[0] + n + k * HIGH
            assert combined <= q.B and orders == 358
            print("including identity labels", combined, "spare", q.B - combined, flush=True)
        finally:
            r.exceptional.cache_clear()
            r.prefix.cache_clear()


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__, allow_abbrev=False)
    parser.add_argument("--only", choices=("local", "critical", "inherited", "audit"))
    args = parser.parse_args()
    if args.only in (None, "local"):
        local()
        arithmetic()
    if args.only in (None, "critical"):
        for i in (I, SLOPE):
            for h in (LOW, HIGH):
                critical(i, h)
    if args.only in (None, "inherited"):
        inherited()
    if args.only == "audit":
        inherited(audit=True)
    if not args.only:
        print("PASS", A, n - A, n - A + 1)
