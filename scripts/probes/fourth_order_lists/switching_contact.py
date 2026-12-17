"""Half-rate joint LIST replay at 722,281,948 marked hits.

Run python3 -B -m scripts.probes.fourth_order_lists.switching_contact.
See switching-contact.md for the coefficient argument and geometric inputs.
"""

import argparse
import json
from multiprocessing import get_context
from pathlib import Path
from unittest.mock import patch

from . import affine_multigrade as cone, combined_722298 as base
from . import contact_histogram as histogram
from .combined_722298 import N, REGULAR, require

D = N // 2 - 1
HITS = 722281948


def initial():
    """Change a single primary source and its height slope, retaining the cuts."""
    from . import initial_degree_bridge as bridge

    c = bridge.c
    old_primary = c.primary

    def primary(w, d, grade, spec, scope):
        if (w, d, grade) != (12, 26, 93):
            return old_primary(w, d, grade, spec, scope)
        require(c.A == HITS and scope == {(12, 26)}, "actual boundary marking")
        board = (20000000, 14800000, 26901750, 2772500, 93980000)
        c.source_guards(board, HITS)

        def check(A):
            args = (board, A, d, w, grade, 29, 84)
            rec = c.fc.comparison(*args, 101)
            require(rec == c.fc.comparison(*args, 100003), "height-cut specializations")
            return rec

        before = check(HITS - 1)
        Z, P, U, rank, surplus, mass, charge, margin = check(HITS)
        require(charge == c.charge(d, w, board[2], board[1]) < REGULAR, "boundary bill")
        require(margin == 19 and before[-1] == -83, "strict primary crossing")
        print("PASS revised primary", w, d, grade, margin, flush=True)
        return dict(w=w, d=d, grade=grade, support=board, height_slope=[29, 84],
                    Z=Z, P=P, U=U, rank=rank, surplus=surplus, mass=mass, charge=charge,
                    margin=margin, predecessor=before)

    with patch.object(bridge, "A", HITS), patch.object(c, "primary", primary):
        report = bridge.verify()
    require(c.REMAINING == REGULAR and report["hits"] == HITS, "boundary reserve")
    require(bridge.upper.A == 722000000 <= HITS, "upper marking")
    require(report["boundary"][1]["grade"]["height_slope"] == [29, 84], "new primary")
    return report


def coefficient(d, ordinate, board, grade):
    """Signed comparison when the coefficient of Y1^8 has known Y0-degree."""
    m, W, V, c, j, rho = board
    b = m + j * rho
    require(8 + ordinate <= d and b > (rho + 1) * (d + 8), "positive orders")
    require(0 < rho and b * N + 5 < cone.BUDGET, "characteristic budget")
    p = W, V, c, (() if grade is None else ((2, 1, 429000),))
    q = W - 8, V - d, c - 1, (() if grade is None else ((2, 1, 429000 - grade),))
    cone.support_guard(*p)
    cone.support_guard(*q)

    def data(k):
        Z, T, U = cone.moments(*p, k)
        Y, t, u = cone.moments(*q, k)
        costs = [
            cone.rank(b - rho * g, *p, k) - cone.rank(b - (rho + 1) * g, *q, k)
            for g in range(d + 9)
        ]
        return Z, T, U, Y, t, u, costs

    row = data(101)
    require(row == data(100003), "two coefficient cone specializations")
    Z, T, U, Y, t, u, costs = row
    z = Z - Y
    X = Y - rho * z
    require(z > 0 and X > 0, "quotient width and excess price")
    delta = d * D - 8
    limit = delta + HITS - D + 4
    raw = (HITS * b - rho * limit) * z - D * (T - t) + U - u + delta * Y - N * max(costs)
    loss = [max(costs) - v for v in costs]
    best = histogram.optimum(loss, HITS, limit, X, rho * z)
    min_saving = min(loss[:ordinate + 1])
    exceptional = (d - 8 - ordinate) * D
    surplus = raw + X * (N - exceptional)
    require(min_saving >= X and surplus > 0, ("coefficient savings", d))
    print("PASS coefficient", d, "raw", raw, "surplus", surplus, flush=True)
    return dict(degree=d, ordinate=ordinate, board=board, grade=grade, order=b,
                Z=Z, Y=Y, slope=(b - rho) * z, X=X, loss=loss, minimum=min_saving,
                raw=raw, relaxed=raw + best["gain"], surplus=surplus)


def low_part():
    """Only the 55 terminal cases are used. The initial bridge owns all cuts."""
    from . import fibre_low_weight as low, joint_caps_half as joint

    low.REPORT.clear()
    low.SIGNED_CAPS.clear()
    e = low.af.e
    old_affine = e.affine
    old_schedule = low.cd.schedule
    target = (6, (1,) * 11 + (2,) * 3)
    m, W, V, c, j, _ = e.AFFINE[23]
    require((m, W, V, c) == e.u.COMMON and j == 18, "unchanged degree-23 charge")

    def affine(d, grade=None, **kwargs):
        if (d, grade) != (23, 54):
            return old_affine(d, grade, **kwargs)
        require(kwargs["A"] == HITS and "top" not in low.REPORT, "degree 23, grade 54")
        top = coefficient(d, 15, (m, W, V, c, j, e.PRICES[-1]), grade)
        require(top["raw"] <= top["relaxed"] < 0, "unconstrained histogram fails")
        low.REPORT["top"] = top
        return top["surplus"] // top["slope"]

    def reserve(cutoff):
        _, ds, _, states, _ = e.er.ceilings(8, (1,) * 13)
        require(ds == [13] and max(g for g, _, h in states if h == 0) == 13,
                "thirteen-root branch")
        board = e.AFFINE[22]
        require(board[1] <= low.SOURCE8[1] and board[2] <= low.SOURCE8[2],
                "degree-22 section caps")
        row = coefficient(22, 13, board, None)
        require((-row["raw"]) // row["X"] + 1 == cutoff, "inherited excess cutoff")
        low.REPORT["reserved"] = row

    def schedule(src, curves, mass, hits, order):
        if order == low.SOURCE8[0]:
            return old_schedule(src, curves, mass, hits, order, safety=2000)
        if order != low.SOURCEM[0] or len(curves) != 1:
            return old_schedule(src, curves, mass, hits, order)
        B, Q, _ = low.fm.row(*target, low.fm.CERTIFICATES[target], hits)
        if curves != [(B, Q)]:
            return old_schedule(src, curves, mass, hits, order)
        require(hits == HITS and mass == low.cd.mass(low.SOURCEM, 23, 9, 1, 81)
                and "switch" not in low.REPORT, "unique switching pattern")
        fresh = [low.fm.row(*target, co, hits) for co in joint.MOMENT_PRICES]
        require(all(n == 7849 for _, _, n in fresh), "all marked fibre states")
        alternatives = [(b, q) for b, q, _ in fresh]
        rows, choices = joint.switching_schedule(src, alternatives, mass, hits, order)
        low.REPORT["switch"] = dict(prices=joint.MOMENT_PRICES, states=7849,
                                    curves=alternatives, rows=rows, choices=choices)
        print("PASS switching descent", rows, choices, flush=True)
        return rows

    require(6 * HITS >= N and 10 * (HITS - D - 1) >= N, "graph hypotheses")
    with (
        patch.multiple(low, A=HITS, G=HITS - D + 4),
        patch.object(low.ep.hl, "count", low.signed.dp.cached_counter()),
        patch.object(e, "affine", affine),
        patch.object(low.cd, "schedule", schedule),
    ):
        low.fm.controls()
        cover = low.weights_eight_ten(reserve_check=reserve)

    report = low.REPORT
    report["scope"] = "55 terminal low-weight comparisons, 48 needed after initial bridge"
    require(len(cover) == 55 and report["remaining_population"] == REGULAR, "low coverage")
    require({"top", "reserved", "switch"} <= report.keys(), "three replacements")
    require(len(report["moment_rows"]) == 1208, "moment coverage")
    require(cover[1, 8, 23] == e.cost(23), "unchanged degree-23 population")
    return report


def degree25():
    """Project the weighted rows to the inventory's t+x grades."""
    from . import degree25_weighted as weighted

    with patch.object(weighted, "TARGET", HITS):
        report = weighted.verify()
    require(report["hits"] == HITS and report["endpoint"] <= HITS, "weighted marking")
    fine = report["rows"]
    indexed = {}
    for r in fine:
        q, (mu,) = r["q"], r["grades"]
        require(r["degree"] == 25 and (q, mu) not in indexed, "unique degree-25 row")
        costs = r["costs"]
        loss = [max(costs) - v for v in costs]
        trial = histogram.optimum(loss, HITS, 24 * D + HITS - 7, r["sigma"], r["Y"] - r["sigma"])
        old = r["left"] - N * max(costs) - (weighted.A - HITS) * r["base_slope"]
        require(old + trial["gain"] >= r["target_surplus"] > 0, "weighted histogram")
        r["histogram"] = trial
        indexed[q, mu] = r
    require(set(indexed) == {(q, mu) for q in (1, 2) for mu in range(75, 98)},
            "complete 3t+2x grades")
    rows = []
    for q in (1, 2):
        for nu in range(25, 37):
            # The monomials attaining the two grades may be different.
            grades = list(range(max(75, 3 * nu - 11), 2 * nu + 26))
            selected = [indexed[q, mu] for mu in grades]
            rows.append(dict(degree=25, q=q, grade=nu, weighted_grades=grades,
                             charge=max(r["charge"] for r in selected),
                             surplus=min(r["target_surplus"] for r in selected)))
    return dict(hits=HITS, rows=rows, weighted=report,
                least_integer_marking=report["endpoint"],
                least_floor=min(r["target_surplus"] // r["priced"]["slope"] for r in fine))


def part(name):
    require(__debug__, "Inherited checks require assertions enabled")
    if name == "initial":
        return initial()
    if name == "low":
        return low_part()
    if name == 25:
        return degree25()
    if name == 26:
        from . import affine_degree_schedule as late

        require(late.REMAINING == REGULAR, "affine reserve")
        report = late.verify(HITS, degrees=(26,), dual=histogram.dual, controls=False)
        failed = {(r["q"], r["grade"]) for r in report["rows"] if r["original_surplus"] <= 0}
        require(failed == {(1, 34), (2, 34)}, "grade-34 corrections")
        return report
    return base.part(name, HITS)


def main():
    parser = argparse.ArgumentParser(description=__doc__, allow_abbrev=False)
    parser.add_argument("--jobs", type=int, choices=range(1, len(base.PIECES) + 1), default=1)
    parser.add_argument("--report", type=Path)
    args = parser.parse_args()
    require(__debug__, "Run without -O to retain the inherited exact checks")
    histogram.controls()
    with get_context("spawn").Pool(args.jobs, maxtasksperchild=1) as pool:
        reports = dict(zip(base.PIECES, pool.map(part, base.PIECES, chunksize=1), strict=True))
    result = base.combine(reports, HITS, 351459877)
    if args.report:
        args.report.write_text(json.dumps(result, indent=2, default=cone.json_default) + "\n")


if __name__ == "__main__":
    main()
