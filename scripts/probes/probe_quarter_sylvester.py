#!/usr/bin/env python3
"""Integer and rational checks for quarter-sylvester.md.

The local coefficient implications use two independent Taylor expansions.
The global geometric argument is written, with separate Lean lemmas.
"""

import argparse
from contextlib import contextmanager
from fractions import Fraction as F
from math import lcm
from unittest.mock import patch

if __package__:
    from . import probe_quarter_high_tail as tail
    from .probe_quarter_eighth_contact import independent_rows, add_scaled
else:
    import probe_quarter_high_tail as tail
    from probe_quarter_eighth_contact import independent_rows, add_scaled

if not __debug__:
    raise SystemExit("Run with assertions enabled")

n, k, D = tail.n, tail.k, tail.D
q, r, p = tail.q, tail.r, tail.p
audit, contact = tail.audit, tail.contact
GAIN = 107007
A = tail.old.A - GAIN
BASE = tail.BASE
TILT = (*tail.TILT[:6], 42000, 1)
TWO = (843800, 244950, 1766400, 490300, 314300, 843800, 44356, 2)
EDGE = 9 + F(120000000, D)


def parameters():
    uniform, rows = tail.parameters()
    uniform = list(uniform)
    uniform[0] = ("Primary", 67, 52, 14, 2264, 29, [])
    uniform[1] = ("Bridge", 80, 62, 17, 2380, 34, q.trans(1512, 80, 23))
    uniform[2] = ("Early", 153, 122, 34, 4200, 69, q.trans(625, 36, 11))
    # Below 6.22 D the product is a singleton. Its integer excess is
    # at most floor((6.22 - 4) D / 3).
    split = F(311, 50)
    excess = (split - 4) * D // 3
    assert 4 < split < 8 and excess == 37 * D // 50
    uniform[3] = (
        *uniform[3][:-1],
        [(2, 2, 6, split), (2, 2, 6, 4, excess)],
    )
    short = [
        uniform[4][-1][0],
        (590, 4, 4, 4),
        (495, 5, 4, 5),
        (370, 6, 4, 6),
        (295, 7, 4, 7),
        (248, 8, 4, 8),
        (221, 9, 4, 9),
        (217, 9, 4, 10),
        (215, 9, 4, F(21, 2)),
    ]
    uniform[4] = (*uniform[4][:-1], short)
    uniform[5] = (*uniform[5][:-1], [(2, 2, 5, EDGE), *uniform[5][-1][1:]])
    rows[0] = (5, 2, 7, 2, 625, 4, 8, 69500, 19750, 210000000, 69500, 180850, 4031, 4)
    rows[1] = (
        5,
        8,
        8,
        8,
        625,
        8,
        9,
        70500,
        20500,
        210000000,
        70500,
        174900,
        3962,
        4,
    )
    rows[2] = rows[3] = (
        4,
        10,
        10,
        189,
        201,
        10,
        11,
        86200,
        23355,
        202000,
        46500,
        180390,
        583,
        6,
    )
    for j, data in zip((5, 6, 7), (BASE, TILT, TWO), strict=True):
        w, ell, v, u, _, _, slope, _ = data
        rows[j] = (4, 11, 11, 170, 214, 11, 14, w, ell, contact.H, u, v, slope, 6)
    rows[10] = (*rows[10][:6], EDGE, *rows[10][7:-2], 3750, 4)
    rows[11] = (*rows[11][:6], EDGE, *rows[11][7:])
    rows[12] = (4, 9, 9, 215, 220, 9, 10, *rows[12][7:])
    rows.append(
        (4, 10, 10, 202, 214, 10, 11, 85500, 23355, 202000, 46500, 180240, 550, 6)
    )
    rows.append(
        (4, 9, 10, 215, 216, 10, F(21, 2), 85500, 23355, 202000, 46500, 180290, 531, 6)
    )
    rows.append(
        (5, 8, 8, 8, 625, 9, EDGE, 70000, 20500, 100000000, 70000, 174950, 3815, 4)
    )
    assert rows[1][6] == rows[15][5] == 9
    return tuple(uniform), rows


@contextmanager
def configured(*, gain=GAIN, primary=2264, bridge_entry=1512, plan=parameters):
    agreements = tail.old.A - gain
    with (
        patch.multiple(
            p,
            GAIN=gain,
            A=agreements,
            PRIMARY_HEIGHT=primary,
            MIXED={0: 49, 1: 58, 2: 114},
            parameters=plan,
        ),
        p.configured(),
        patch.object(tail.previous, "A", agreements),
        patch.multiple(
            r,
            ENTRIES=((primary, 121, 52), (bridge_entry, 80, 23), (625, 36, 11)),
            LO=170,
            JOINT={**r.JOINT, 7: (TWO[4], 2)},
            W=855000,
            L=251000,
            V=1769000,
            final_fees=tail.previous.fees,
        ),
    ):
        assert r.UNIFORM[0][4] == r.ENTRIES[0][0]
        assert all(r.UNIFORM[j][-1] == q.trans(*r.ENTRIES[j]) for j in (1, 2))
        assert r.ROWS[2] == r.ROWS[3]
        assert (r.LO, r.HI) == (170, 214)
        assert all(r.ROWS[j][3:5] == (r.LO, r.HI) for j in (5, 6, 7))
        yield


def canonical(rows):
    return sorted(tuple(sorted(row.items())) for row in rows)


def prove_targets(g, grade, targets, *, joint_two=False, omit=()):
    """Produce combinations and check their integer images in the second expansion."""
    rows = list(contact.chart_rows(g, grade, omit, joint_two=joint_two))
    other = independent_rows(g, grade, joint_two=joint_two, omit=omit)
    assert canonical(rows) == canonical(other)
    pivots = {}
    for index, source in enumerate(rows):
        row, combination = dict(source), {index: F(1)}
        while row:
            col = min(row)
            scale = row[col]
            if col not in pivots:
                pivots[col] = (
                    {c: v / scale for c, v in row.items()},
                    {c: v / scale for c, v in combination.items()},
                )
                break
            pivot, eq = pivots[col]
            add_scaled(row, pivot, -scale)
            add_scaled(combination, eq, -scale)
    scales = set()
    lookup = {tuple(sorted(row.items())): row for row in other}
    for target in targets:
        row, combination = dict(target), {}
        while row:
            col = min(row)
            scale = row[col]
            pivot, eq = pivots[col]
            add_scaled(row, pivot, -scale)
            add_scaled(combination, eq, scale)
        scale = lcm(*(x.denominator for x in combination.values()))
        image = {}
        for i, x in combination.items():
            coefficient = x * scale
            assert coefficient.denominator == 1
            add_scaled(
                image, lookup[tuple(sorted(rows[i].items()))], coefficient.numerator
            )
        assert image == {c: scale * x for c, x in target.items()}
        assert 0 < scale < q.P
        scales.add(scale)
    return scales


def local():
    # a is the horizontal exponent, s the centred value exponent.
    for g in (6, 7):
        targets = {}
        for a in range(g):
            for s in range(g):
                if 4 * a + s < g or (g, a, s) == (7, 2, 0):
                    targets.setdefault(s + 4, []).append({(a, s, 4, 0, 0): 1})
                if 2 * a + s < g:
                    target = {(a, s, 2, 1, 0): 1}
                    if s:
                        target[a, s - 1, 4, 0, 0] = 1
                    targets.setdefault(s + 3, []).append(target)
        scales = set()
        for grade, requests in sorted(targets.items()):
            scales.update(prove_targets(g, grade, requests))
        total = sum(map(len, targets.values()))
        assert total == {6: 20, 7: 27}[g]
        print(
            "mixed Taylor identities",
            g,
            total,
            "denominators",
            sorted(scales),
            flush=True,
        )


def determinant(f, g):
    """Minimize over every permutation of the padded Sylvester matrix."""
    m, n0 = len(f) - 1, len(g) - 1
    costs = {0: 0}
    for coeffs, multiplicity in ((f, n0), (g, m)):
        for shift in range(multiplicity):
            new = {}
            for mask, cost in costs.items():
                for j, val in enumerate(coeffs):
                    bit = 1 << (j + shift)
                    if mask & bit:
                        continue
                    key = mask | bit
                    if key not in new or cost + val < new[key]:
                        new[key] = cost + val
            costs = new
    return costs[(1 << (m + n0)) - 1]


def determinants():
    for g in (6, 7):
        z = [max(0, (g - j + 3) // 4, 3 * int(g == 7 and j == 0)) for j in range(8)]
        other = [max(0, (g - j + 1) // 2) for j in range(9)]
        orders = [determinant(z, other)]
        for bound in (0, g - 1, g):
            v = [max(x, (bound - j + 1) // 2) for j, x in enumerate(z)]
            orders.append(determinant(v[1:], v[:-1]))
        cubic = [x - 1 for x in z[:4]]
        orders.append(determinant(cubic[1:], cubic[:-1]))
        assert orders == {6: [12, 8, 11, 15, 1], 7: [18, 12, 16, 21, 3]}[g]
        print("Sylvester orders", g, orders, flush=True)


def ranks(audit_mode, *, agreements=A, profiles=(BASE, TILT, TWO)):
    for h in (170, 214):
        for data in profiles:
            v, beta, value = tail.rank_profile(h, data, audit_mode, agreements)
            if data == BASE:
                assert min(v) > 0 and n * beta >= 2200000
                assert min(v[:4]) >= 10840000 and min(v[4:6]) >= 1840000
                assert min(v[8:]) >= 1700000
                # Charge the whole discounted rank, not only the improvement.
                assert min(v[:5] + v[9:]) > 3800000
                assert min(value(g, 10000) for g in range(5, 9)) > 3800000
            elif data == TILT:
                assert n * beta >= 6050000
                assert min(v[:4]) >= 16884000 and min(v[4:6]) >= 4384000
                assert v[6] >= 894000 and v[7] >= -824000 and min(v[8:]) >= -856000
            else:
                assert min(v) > GAIN and beta > 0
            print(
                "height",
                h,
                "slope",
                data[6],
                "count",
                len(v),
                "floors",
                [min(w) // 1 for w in (v[:4], v[4:6], [v[6]], [v[7]], v[8:])],
                "n beta",
                n * beta // 1,
                flush=True,
            )


def geometry():
    # The simultaneous linear implications are also checked in Lean.
    assert (n, k, D, A) == (1073741824, 268435456, 268435455, 485536195)
    assert 1700000 * 68000000 > n * GAIN
    assert 2200000 * 53000000 > n * GAIN
    assert (894000 - GAIN) * n - 32000 * 68000000 > 1718000 * F(181, 100) * D
    assert (
        3490000 > 1718000 * 2 and 12500000 > 1718000 * 7 and 6050000 > 1718000 * F(7, 2)
    )
    for u in (0, 68000000):
        for a in (0, 53000000):
            for e in (0, 53000000):
                b = F(181, 100) * D + 2 * u + 7 * a + F(7, 2) * e
                assert b > D + 2 * (e + a)
                assert n - u + 2 * b > 6 * D + 4 * (e + a)
                assert 12 * (n - u) + 6 * b > 56 * D + 15 * e
                budget = 42 * D + 12 * e - 8 * (n - u) - 4 * b
                assert budget < 3 * (n - u - 2 * e)
                assert budget < 7 * (A - u - D - e)
                assert 4 * D * (6 * (n - u) + b) > 3 * n * (8 * D + e)
                assert 8 * D * (16 * n - 13 * u - 3 * a + 3 * b) > 15 * n * (9 * D + e)
    assert 7 * D + 53000000 < 2 * (n - 68000000)
    assert 3 * D + 53000000 < n - 68000000
    assert A - 68000000 - 53000000 > D + 53000000
    assert F(5, 8) * 3800000 - F(10000 * D, 1231150) > GAIN
    print("aggregate bounds passed", flush=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__, allow_abbrev=False)
    parser.add_argument(
        "--only", choices=("contact", "uniform", "signed", "coverage", "audit")
    )
    mode = parser.parse_args().only
    extra = mode == "audit"
    with configured():
        if mode in (None, "contact", "audit"):
            local()
            determinants()
            contact.local()
            geometry()
            ranks(extra)
        if mode in (None, "uniform", "audit"):
            p.uniform(independent=extra)
        if mode in (None, "signed", "audit"):
            tail.signed(extra, agreements=A, expected=987)
        if mode in (None, "coverage", "audit"):
            largest, triple = r.coverage()
            assert (largest, triple) == (
                154094609464419317820567042773927745555,
                (114, 16, 4),
            )
            bill = largest + n + 214 * k
            assert bill < q.B
            print("including identity labels", bill, "spare", q.B - bill, flush=True)
        if extra:
            p.low_degree_audit()
            with patch.object(audit, "exceptional_other", p.exceptional_other):
                audit.accounting()
                audit.cleared_degree()
        print("PASS", mode, A, n - A, n - A + 1, flush=True)


if __name__ == "__main__":
    main()
