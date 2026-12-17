"""Join the complete fourth-order half-rate list certificate at 722,297,983 hits.

Run python3 -B -m scripts.probes.fourth_order_lists.combined_722298.
See docs/research/proximity-gap/combined-722298.md for the geometric assumptions.
A single worker is sufficient. Isolate components so cached counts at one marking
cannot be used inadvertently at a different marking.
"""

import argparse
import json
from multiprocessing import get_context
from pathlib import Path

HITS = 722297983
N = 2**30
REGULAR = 146759943553630590310599705471681762236
PIECES = ("initial", "low", "early", "twelve", 25, 26, 27, 28)


def require(ok, message):
    if not ok:
        raise ArithmeticError(message)


def part(name, hits=None):
    # The marked_contact_half client also overrides HITS in its isolated worker.
    if hits is None:
        hits = HITS
    require(__debug__, "Inherited cone and residual checks require assertions enabled")
    if name == "initial":
        from . import initial_degree_bridge as bridge

        report = bridge.verify()
        require(bridge.c.REMAINING == REGULAR, "bridge reserve")
        require(
            bridge.upper.A == 722000000 and report["hits"] == 722283000 <= hits,
            "boundary marking",
        )
        return report
    if name == "low":
        from . import fibre_low_weight as low

        cover = low.verify(hits)
        require(
            len(cover) == 55 and low.REPORT["remaining_population"] == REGULAR,
            "low coverage",
        )
        require(
            len(low.REPORT["moment_rows"]) == 1208
            and max(n for _, n in low.REPORT["moment_rows"]) == 29,
            "moment schedules",
        )
        return low.REPORT
    if name == "early":
        from . import graded_eleven as early

        rows, prices = early.verify(hits)
        require(early.late.pr.REMAINING == REGULAR, "early reserve")
        require([r["degree"] for r in rows] == [22, 23, 24], "early degrees")
        for row in rows:
            require(
                not row["failed"] and row["agreements"] == hits,
                "unresolved early grade",
            )
        return {"rows": rows, "prices": prices}
    if name == "twelve":
        from . import twelve_weight_specific as twelve

        twelve.band_checks()
        report = twelve.full_check()
        require(
            report["hits"] == 722000000 <= hits and twelve.c.REMAINING == REGULAR,
            "degree-twelve reserve",
        )
        return report
    from . import affine_degree_schedule as late

    require(
        name in (25, 26, 27, 28) and late.REMAINING == REGULAR,
        "affine degree and reserve",
    )
    return late.verify(hits, degrees=(name,), controls=name == 25)


def combine(results, hits=HITS, expected_first=351443842):
    from . import graded_moments as kernel, combined_722349 as earlier

    universe = frozenset(earlier.outer.old.ref.rs.TERMINAL)
    require(earlier.outer.old.ref.rs.ap.A == 722000000, "inherited marking")
    require(
        len(universe) == 268 and universe == kernel.TERMINAL,
        "two independent residual inventories",
    )
    require(
        kernel.REMAINING == REGULAR == earlier.outer.old.ref.REMAINING < kernel.BUDGET,
        "reserve",
    )
    prices = {}

    def add(key, bill, source):
        require(key in universe and key not in prices, ("residual partition", key))
        require(
            type(bill) is int and 0 < bill < REGULAR,
            ("population bound", source, key, bill),
        )
        prices[key] = (bill, source)

    initial = results["initial"]
    cuts = initial["primary"]
    require(
        [(r["w"], r["d"]) for r in cuts]
        == [(8, 40), (9, 37), (10, 35), (11, 31), (12, 28), (13, 23)],
        "cuts",
    )
    for key in sorted(universe):
        _, w, d = key
        eligible = [r["charge"] for r in cuts if w >= r["w"] and d >= r["d"]]
        if eligible:
            add(key, min(eligible), "primary")
    require(len(prices) == 172, "primary count")
    for r in initial["affine"]:
        add((r["q"], r["w"], r["d"]), r["charge"], "boundary affine")
    for r in initial["upper_boundary"]:
        for q in r["q"]:
            add((q, r["w"], r["d"]), r["charge"], "boundary high weights")
    for r in initial["boundary"]:
        for q in r["q"]:
            add((q, 12, r["d"]), r["population_bound"], "boundary twelve")
    remaining = universe - prices.keys()
    require(
        len(remaining) == 68 and set(initial["remaining"]) == remaining, "old 68 cases"
    )
    low = {(q, w, d): bill for q, w, d, bill in results["low"]["charges"]}
    require(
        len(low) == 55 and len(low.keys() & remaining) == 48,
        "duplicate low-weight checks",
    )
    for key in sorted(remaining):
        if key[1] <= 10:
            add(key, low[key], "full-fibre")
    for row in results["early"]["rows"]:
        for q in (1, 2):
            add((q, 11, row["degree"]), row["charge"], "graded eleven")
    for d in range(25, 29):
        report = results[d]
        require(
            report["hits"] == hits and report["least_integer_marking"] <= hits,
            "late marking",
        )
        for q in (1, 2):
            rows = [r for r in report["rows"] if r["q"] == q]
            require(
                [r["grade"] for r in rows] == list(range(d, d + 12)),
                ("complete grades", d, q),
            )
            require(
                all(r["degree"] == d and r["surplus"] > 0 for r in rows),
                "late signed test",
            )
            add((q, 11, d), max(r["charge"] for r in rows), "affine eleven")
    for d, bill in results["twelve"]["population_bounds"].items():
        for q in (1, 2):
            add((q, 12, d), bill, "weight twelve")
    require(prices.keys() == universe, "all 268 cases")
    require(N - hits + 1 == expected_first, "endpoint")
    summary = {
        "agreements": hits,
        "first_failure_at_least": N - hits + 1,
        "inventory": len(prices),
        "tail": len(remaining),
        "largest_bound": max(v for v, _ in prices.values()),
        "largest_tail_bound": max(prices[key][0] for key in remaining),
        "regular_population": REGULAR,
        "smallest_late_margin": min(results[d]["least_floor"] for d in range(25, 29)),
    }
    print("VERIFIED joint list certificate", summary, flush=True)
    return {
        "summary": summary,
        "bounds": [[*k, *prices[k]] for k in sorted(prices)],
        "checks": results,
    }


def main():
    parser = argparse.ArgumentParser(description=__doc__, allow_abbrev=False)
    parser.add_argument(
        "--jobs", type=int, choices=range(1, len(PIECES) + 1), default=1
    )
    parser.add_argument("--report", type=Path)
    args = parser.parse_args()
    require(__debug__, "Run without -O to retain the inherited exact checks")
    with get_context("spawn").Pool(args.jobs, maxtasksperchild=1) as pool:
        results = dict(zip(PIECES, pool.map(part, PIECES, chunksize=1), strict=True))
    report = combine(results)
    if args.report:
        args.report.write_text(json.dumps(report, indent=2) + "\n")


if __name__ == "__main__":
    main()
