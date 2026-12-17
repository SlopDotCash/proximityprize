"""Exact terminal weight 8..10 replay; see fibre-low-weight.md.

Standard-library-only runner using the in-tree exact counting engines and price
certificates. Imported engines use assertions, so -O is rejected explicitly.
This verifies three low-weight degree cutoffs and 55 terminal triples,
including all 48 low-weight triples in the preceding 68-case census.
It proves no complete list bound.
"""

import argparse
import json
from pathlib import Path
from fractions import Fraction as F
from math import lcm
from unittest.mock import patch
from . import combined_722349 as base
from . import graded_contact as graded
from . import curvature_descent as cd
from . import fibre_moments as fm
from math import ceil
from types import SimpleNamespace
from .combined_722349 import af, ep, signed, outer, N, D, require

A = 722298000
G = A - D + 4
REPORT = {}
SOURCE8 = (321000, 237675, 430090, 43950, 1513450)
SOURCEM = (320000, 237343, 429370, 44154, 1502283)
SIGNED_CAPS = {}
MOMENT_PRICES = {
    (8, (1,) * 8 + (2,) * 3): [
        8924728568,
        -21517640000,
        29500000000,
        31064465,
        183810229,
        88359408,
        0,
        0,
    ],
    (6, (1,) * 11 + (2,) * 3): [
        11476757471,
        -28670750000,
        34500000000,
        28781846,
        111826316,
        136516018,
        0,
        0,
    ],
    (4, (4,) * 5): [12047354889, -31085510000, 36500000000, 448269509, 0],
}


def graded_reserved(cutoff):
    """All actual grades of the weight-eight 13-root coefficient, e<=cutoff."""
    u = af.u
    er = af.er
    M = u.M
    d = 22
    m, W, v, c, H = (266125, 228935, 357407, 46981, 805000)
    cp, price, j = 155208600, 4084437, 17
    require(cp >= M and 24 * price <= cp, "content and pair height prices")
    require(W <= SOURCE8[1] and v <= SOURCE8[2], "actual direct cofactor caps")
    require(
        4 * c <= W <= v < D + 1 - 2600 and 2 * m * N + 5 < ep.BUDGET,
        "direct support and witness",
    )
    _, ds, _, states, _ = er.ceilings(8, (1,) * 13)
    require(ds == [13], "coefficient group")
    sp = (W, v, c, ((2, 1, H),))
    Z, T, U = ep.hl.dimensions(SimpleNamespace(W=W, v=v, c=c), sp[3])
    R = er.rank(m, sp)
    require(R == ep.hl.rank(m, *sp, k=101)[2], "direct source rank specialization")
    for mu in (50, 51, 52):
        require(
            4 * (c - 1) <= W - 8 <= v - d and H - mu >= 2 * (v - d),
            "multiplier support",
        )
        mp = (W - 8, v - d, c - 1, ((2, 1, H - mu),))
        Y, t, b = ep.hl.dimensions(SimpleNamespace(W=W - 8, v=v - d, c=c - 1), mp[3])
        require(Z > Y > 0, "positive quotient")
        require(
            all(
                er.rank(t0, mp) == ep.hl.rank(t0, *mp, k=101)[2]
                for t0 in (m - j, m - j - 1)
            ),
            "direct multiplier rank specializations",
        )
        slope = er.rank(m - j, mp) - er.rank(m - j - 1, mp)
        require(0 <= slope <= Y, "integer supporting slope")
        offset = R - er.rank(m - j, mp) - j * slope
        debit = max(
            M * (offset + slope * g) - Y * (cp * h + price * cs[0])
            for g, cs, h in states
        )
        left = m * A * (Z - Y) - D * (T - t) + U - b + (21 * D - 8) * Y
        surplus = (
            M * left - Y * price * 156 * D - N * debit - Y * (cp - M) * (cutoff + D)
        )
        require(surplus > 0, ("graded reserved direct comparison", mu))
        row = [mu, surplus // (M * Y), len(states)]
        REPORT.setdefault("graded_reserved", []).append(row)
        print("graded reserved direct", row, flush=True)


def weights_eight_ten(*, reserve_check=None):
    if reserve_check is None:
        reserve_check = graded_reserved
    e, a, s = af.e, af.a, af.s
    u, er, nw = e.u, e.er, e.nw
    MAXIMUM = af.MAXIMUM
    schedules = {}
    grade_rows = []
    affine_charges = {}
    affine_margins = []
    CUTOFF = 0

    def check_signed():
        old, nr = (s.old, s.nr)
        compare, schedule = (old.comparisons, nr.schedule)
        checked = []

        def upgraded(un, prices):
            for q in (1, 2):
                key = (10, 25, q, 8, (1,) * 8 + (2,) * 4)
                row = prices[*key, 94]
                require(
                    all((prices[*key, mu] == row for mu in range(88, 95))),
                    "arithmetic or coverage condition",
                )
                require(
                    row[0] == [50000, 42013, 67994, 8482]
                    and row[1] == 1
                    and (len(row[2]) == 2),
                    "arithmetic or coverage condition",
                )
                prices[*key, 95] = row
            candidate_supports = [
                [100000, 84026, 135988, 16964],
                [50000, 42171, 68159, 8676, 232843],
                [50000, 41013, 67494, 8382, 236000],
                [49000, 42013, 67994, 8782, 235982],
            ]
            for key, row in prices.items():
                w, d, q, r, p, mu = key
                if min(old.signed(d, w, q, r, p, mu, row)) > 0:
                    continue
                alternatives = []
                for sp in candidate_supports:
                    candidate = [sp, *row[1:]]
                    margin = min(old.signed(d, w, q, r, p, mu, candidate))
                    alternatives.append((margin, candidate))
                margin, candidate = max(alternatives)
                require(margin > 0, ("signed support alternatives", key, margin))
                prices[key] = candidate
                REPORT.setdefault("changed_signed", []).append(
                    [w, d, q, r, list(p), mu, candidate, margin]
                )
            compare(un, prices)

        def repriced(source, prices, un):
            prices[4, (4,) * 5] = [9577101852, -23709570000, 31000000000, 448490000, 0]
            prices[6, (1,) * 11 + (2,) * 3] = [
                10790838512,
                -26641590000,
                33000000000,
                28781846,
                111826316,
                136516018,
                0,
                0,
            ]
            total = states_total = 0
            for d in range(22, 26):
                for r in range(3, 11):
                    if not any(
                        w >= r and d <= old.TOP[w] and 2 * r < 2 * w + 1
                        for w in old.TOP
                    ):
                        continue
                    L = nr.mass(d, 3 * d + 2 * r)
                    for p in nr.parts(d - r):
                        if (r, p) in un:
                            continue
                        states = nr.data(r, p)
                        co = prices.pop((r, p), None) or nr.default(p, states)
                        B, Q, count = nr.row(r, p, co, states)
                        seq = schedule(source, B - 1, Q, L)
                        if not seq:
                            require(
                                (r, p) in fm.CERTIFICATES,
                                ("unpriced fibre moment", d, r, p),
                            )
                            co = fm.CERTIFICATES[r, p]
                            B, Q, fibre_count = fm.row(r, p, co, A)
                            REPORT.setdefault("fibre_states", []).append(
                                [d, r, list(p), fibre_count]
                            )
                            seq = cd.schedule(
                                cd.source(SOURCEM, A),
                                [(B, Q)],
                                cd.mass(SOURCEM, d, 9, 1, 3 * d + 2 * r),
                                A,
                                SOURCEM[0],
                            )
                            require(bool(seq), ("refined moment", d, r, p))
                            REPORT.setdefault("refined_moments", []).append(
                                [d, r, list(p), co, len(seq)]
                            )
                        require(
                            bool(seq) and min(x[3] for x in seq) > 0,
                            ("moment", d, r, p),
                        )
                        checked.append((min(x[3] for x in seq), len(seq)))
                        total += 1
                        states_total += count
                print(
                    "refined moments",
                    d,
                    total,
                    states_total,
                    max(n for _, n in checked),
                    flush=True,
                )
            require(
                not prices and total == 1208 and states_total == 567386,
                "moment coverage",
            )

        def track(*args):
            seq = schedule(*args)
            checked.append((min((step[3] for step in seq)), len(seq)))
            return seq

        with (
            patch.multiple(old, comparisons=upgraded, moments=repriced),
            patch.object(nr, "schedule", track),
        ):
            require(s.verify(A) == MAXIMUM, "arithmetic or coverage condition")
        REPORT["moment_rows"] = checked
        require(
            len(checked) == 1208 and min(checked)[0] > 0,
            "arithmetic or coverage condition",
        )
        largest = max(n for _, n in checked)
        require(largest <= 100, "finite section budget")
        for w in s.TOP:
            for d in range(s.LOW[w], s.TOP[w] + 1):
                for q in range(1, w - 7):
                    sections = max(59 if w == 9 else 19, largest)
                    small = (
                        sections
                        * q
                        * ep.phi(d, w, max(nr.v, SOURCEM[2]), max(nr.W, SOURCEM[1]))
                    )
                    _, W, v, _, _ = old.pr.L_ROW
                    large = q * ep.phi(d, w, v, W)
                    charge = ceil(max(small, large) * (D + 1 + 80) ** 3) + 2 * d
                    require(
                        charge < outer.old.ref.REMAINING,
                        "repriced signed/moment population",
                    )
                    SIGNED_CAPS[q, w, d] = charge

    def revised_intervals(d, curves):
        src = cd.source(SOURCE8, A)
        L = cd.mass(SOURCE8, d, 8, 1, 3 * d)
        rows = cd.schedule(
            src, [(F(b), F(q, u.M)) for b, q in curves], L, A, SOURCE8[0]
        )
        require(bool(rows), ("refined weight-eight schedule", d))
        schedules[d] = tuple((int(row[1]), int(row[0])) for row in rows)
        print("refined weight-eight schedule", d, schedules[d], flush=True)

    # Exact degree-22 cutoff, before the Newton comparisons.
    m, W, v, c, j, price = e.AFFINE[22]
    p, q, z, y, constant = u.supports(22, (m, W, v, c))
    L = m + price * j
    left = (A * L - price * (22 * D - 8 + G)) * z + constant + (22 * D - 8) * y
    worst = max(
        N * (er.rank(L - price * g, p) - er.rank(L - price * g - g, q))
        for g in range(31)
    )
    CUTOFF = (worst - left) // (y - price * z) + 1
    require(CUTOFF >= 285294329, "degree-22 cutoff direction")
    print("degree-22 cutoff", CUTOFF, flush=True)
    er.hp.bands()
    counter = er.prior.prior.sh.prices.cached_counter()
    num, den = (F(A, N) ** 2).as_integer_ratio()
    nw.polygons.cache_clear()
    er.ceilings.cache_clear()
    with (
        patch.multiple(nw, SCALE=lcm(*range(1, 20)), LO=A, HI=A, GAP=0, Q=num, DEN=den),
        patch.multiple(
            u, A=A, GAMMA=G, SCHEDULES=af.SCHEDULES, intervals=revised_intervals
        ),
        patch.dict(e.AFFINE, {36: (*u.COMMON, 27, 1991)}),
        patch.object(u, "cost", lambda d: e.cost(d, schedules)),
        patch.object(u.wc.h.tc, "count", counter),
        patch.object(er.prior.prior.sh.triangular_profiles, "count", counter),
        patch.multiple(af, A=A, GAMMA=G, CUTOFF=CUTOFF),
    ):
        e.affine(22, A=A, cutoff=CUTOFF)
        require(CUTOFF > 0, "affine cutoff")
        for idx, row in enumerate(u.DIRECT):
            if idx == 2:
                af.graded_direct(row)
            elif idx == 3:
                reserve_check(CUTOFF)
            else:
                e.direct(row, A, CUTOFF)
        require(
            min(e.affine(23, g, A=A) for g in range(46, 55)) > 0, "graded affine rows"
        )
        require(min(e.affine(d, A=A) for d in range(24, 36)) > 0, "affine rows")
        require(e.affine(36, A=A) > 0, "degree 36")
        u.weighted()
        for key in list(a.TABLE):
            q, w, d = key
            board, pair = (
                ((141400, 117000, 189200, 21825), (20, 1964 - 2 * q))
                if (w, d) == (10, 26)
                else (u.COMMON, a.TABLE[key])
            )
            if key == (1, 10, 26):
                board, pair = ((141150, 117000, 188700, 24700), (20, 1962))
            if key == (1, 9, 25):
                board, pair = ((140875, 119992, 188109, 25321), (19, 2149))
            if (w, d) == (9, 25):
                profile = (181706, 119992, 188109, 25321, 2149, 429000)
                rows = [
                    graded.comparison(q, w, d, mu, profile, A, dual_count=True)
                    for mu in range(50, 60)
                ]
                require(
                    min(row["surplus"] for row in rows) > 0,
                    ("graded weight-nine affine", q, w, d),
                )
                grade_rows.extend(rows)
                affine_charges[key] = max(row["charge"] for row in rows)
                continue
            if (w, d) == (10, 26):
                profile = (
                    141150 + 20 * (1964 - 2 * q),
                    117000,
                    188700,
                    24700,
                    1964 - 2 * q,
                    429000,
                )
                rows = [
                    graded.comparison(q, w, d, mu, profile, A, dual_count=True)
                    for mu in range(52, 63)
                ]
                require(
                    min(row["surplus"] for row in rows) > 0,
                    ("all graded affine comparisons", q, w, d),
                )
                grade_rows.extend(rows)
                affine_charges[key] = max(row["charge"] for row in rows)
                print(
                    "all affine grades",
                    q,
                    w,
                    d,
                    "minimum",
                    min(row["margin"] for row in rows),
                    flush=True,
                )
                continue
            with patch.object(u, "COMMON", board), patch.dict(a.TABLE, {key: pair}):
                margin = a.affine(*key, hits=A)
                require(margin > 0, ("affine", key))
                affine_margins.append([*key, list(board), *pair, margin])
                affine_charges[key] = a.cost(d, w, q)
        for key, (j, rho, _) in (
            outer.ADDED
            | {
                (1, 9, 36): (27, 1740, 0),
                (1, 10, 33): (26, 1740, 0),
                (2, 10, 33): (26, 1736, 0),
                (1, 8, 38): (28, 1790, 0),
                (1, 9, 35): (26, 1790, 0),
                (1, 10, 32): (25, 1790, 0),
                (2, 10, 32): (25, 1786, 0),
            }
        ).items():
            with patch.dict(a.TABLE, {key: (j, rho)}):
                margin = a.affine(*key, hits=A)
                require(margin > 0, ("added affine", key))
                affine_margins.append([*key, list(u.COMMON), j, rho, margin])
                affine_charges[key] = a.cost(key[2], key[1], key[0])
        check_signed()
    nw.polygons.cache_clear()
    er.ceilings.cache_clear()
    REPORT["weight_eight_schedules"] = {str(d): rows for d, rows in schedules.items()}
    REPORT["weight_eight_cutoff"] = CUTOFF
    REPORT["affine"] = affine_margins
    REPORT["graded_affine"] = grade_rows
    cover = {(1, 8, d): e.cost(d, schedules) for d in range(21, 36)}
    cover[1, 8, 36] = er.prior.charge(36, 8, u.COMMON[2], u.COMMON[1])
    for d, rows in schedules.items():
        cover[1, 8, d] = (
            len(rows) * er.prior.charge(d, 8, SOURCE8[2], SOURCE8[1]) + d - 3
        )
    cover.update(SIGNED_CAPS)
    cover.update(affine_charges)
    expected = {
        key
        for key in outer.old.ref.rs.TERMINAL
        if key[1] <= 10
        and not any(
            key[1] >= w and key[2] >= d for w, d in ((8, 39), (9, 37), (10, 34))
        )
    }
    require(
        set(cover) == expected and len(cover) == 55,
        "55 terminal triples after new cuts",
    )
    require(max(cover.values()) < outer.old.ref.REMAINING, "regular population")
    REPORT["agreements"] = A
    REPORT["scope"] = (
        "All weight 8..10 residual-census cases: three cuts and 55 terminal triples; no whole-list claim"
    )
    REPORT["charges"] = [[*key, value] for key, value in sorted(cover.items())]
    REPORT["maximum_charge"] = max(cover.values())
    REPORT["remaining_population"] = outer.old.ref.REMAINING
    print(
        "VERIFIED terminal triples",
        len(cover),
        "agreements",
        A,
        "maximum",
        max(cover.values()),
        flush=True,
    )
    return cover


def main():
    parser = argparse.ArgumentParser(description=__doc__, allow_abbrev=False)
    parser.add_argument("--agreements", type=int, default=722298000)
    parser.add_argument("--report", type=Path)
    args = parser.parse_args()
    verify(args.agreements)
    if args.report:
        args.report.write_text(json.dumps(REPORT, indent=2) + "\n")


def verify(hits, *, reserve_check=None):
    global A, G
    A = hits
    G = A - D + 4
    REPORT.clear()
    SIGNED_CAPS.clear()
    base.REPORT.clear()
    require(__debug__, "Imported exact engines require enabled assertions")
    require(722000000 <= A <= 722349000, "marking range")
    require(6 * A >= N and 10 * (A - D - 1) >= N, "graph hypotheses")
    with patch.object(ep.hl, "count", signed.dp.cached_counter()):
        for w, d in ((8, 39), (9, 37), (10, 34)):
            base.primary(
                w, d, 3 * d, outer.old.base.DEGREE[w][0], hits=A, degree_cut=True
            )
        REPORT["primary"] = base.REPORT["primary"]
        fm.controls()
        return weights_eight_ten(reserve_check=reserve_check)


if __name__ == "__main__":
    main()
