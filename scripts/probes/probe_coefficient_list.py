"""Grade-maximal coefficient budgets for half-rate joint LIST.

The exact integer comparison uses the signed geometry and residual inventory
from joint-boundary-list.md. Run as a module with assertions enabled.
"""

import argparse
import json
from fractions import Fraction as F
from multiprocessing import get_context
from pathlib import Path
from unittest.mock import patch

from scripts.probes import probe_joint_boundary_list as j
from scripts.probes.fourth_order_lists import affine_degree_schedule as late
from scripts.probes.fourth_order_lists import degree25_weighted as weighted
from scripts.probes.fourth_order_lists import graded_moments as kernel

A = 722280265
SPLIT = ((25, 95), (26, 93))
N, D, R, require = j.N, j.D, j.REGULAR, j.require


def pairs(d, w, a, b, grade):
    return [
        (t, x)
        for t in range(d + 1)
        for x in range(min(t, w) + 1)
        if a * t + b * x == grade
    ]


def coefficient(row, t, x):
    """Use only the all-site coefficient budget with a nonnegative price."""
    costs, sigma = row["costs"], row["excess_coefficient"]
    require(sigma >= 0 and 0 <= x <= t <= row["d"], "coefficient price guards")
    cap = (row["d"] - t) * D
    r = t - x
    v = [max(0, (g - r + 4) // 5) for g in range(len(costs))]
    for g, c in enumerate(v):
        require(
            g <= r + 5 * c and (not c or g > r + 5 * (c - 1)), "least required order"
        )
    prices = {F(0), F(sigma)}
    for i, ci in enumerate(costs):
        for h in range(i):
            if v[i] > v[h]:
                p = F(ci - costs[h], v[i] - v[h])
                if 0 <= p <= sigma:
                    prices.add(p)
    candidates = []
    for p in prices:
        num, den = p.as_integer_ratio()
        M = max(den * c - num * k for c, k in zip(costs, v))
        surplus = den * row["left"] - N * M - num * cap
        slope = den * row["denominator"]
        endpoint = A + (-surplus) // slope + 1
        candidates.append((endpoint, p, M, surplus, slope))
    endpoint, price, M, surplus, slope = min(candidates)
    num, den = price.as_integer_ratio()
    require(slope > 0 and 0 < surplus + (endpoint - A) * slope <= slope, "crossing")
    require(all(den * c <= M + num * k for c, k in zip(costs, v)), "all contact debits")
    require(0 <= num <= den * sigma, "unrestricted excess")
    return {
        "t": t,
        "x": x,
        "r": r,
        "cap": cap,
        "price_num": num,
        "price_den": den,
        "intercept": M,
        "surplus": surplus,
        "slope": slope,
        "endpoint": endpoint,
        "excess_coefficient": den * sigma - num,
    }


def compare(d, w, q, a, b, grade, spec):
    W, V, c, order, rho, caps = spec
    require(len(caps) == 1 and caps[0][:2] == (a, b) and min(a, b) > 0, "grade")
    args = (A, d, w, q, (W, V, c, caps), (order, rho), (grade,))
    row = j.comparison(*args)
    require(row == j.comparison(*args, 100003), "two cone specializations")
    marked = j.priced(A, row)
    # Different prices can tie after rounding the crossing to integral hits.
    require(
        marked["least_integer_marking"]
        == j.priced(A, row, True)["least_integer_marking"],
        "hull versus all pair slopes",
    )
    top = pairs(d, w, a, b, grade)
    if (d, w, a, b, grade) == (22, 8, 2, 1, 50):
        # This row is used only for the thirteen-root branch. Its
        # selected coefficient already contributes (21,8).
        require((21, 8) in top, "forced maximizing monomial")
        top = [(21, 8)]
    cases = [coefficient(row, t, x) for t, x in top]
    require(cases or (d, w, grade) == (25, 11, 96), "possible maximizing monomial")
    old = marked["least_integer_marking"]
    coeff = max((c["endpoint"] for c in cases), default=old)
    endpoint = min(old, coeff)
    surplus = marked["surplus"] if old <= coeff else min(c["surplus"] for c in cases)
    charge = kernel.charge(d, w, V, W)
    require(charge < R, "one proper section")
    print("priced", d, w, q, grade, old, coeff, endpoint, flush=True)
    return {
        "degree": d,
        "w": w,
        "q": q,
        "grade": grade,
        "charge": charge,
        "raw": row,
        "marked": marked,
        "coefficient": cases,
        "endpoint": endpoint,
        "surplus": surplus,
        "excess_coefficient": (
            marked["excess_coefficient"]
            if old <= coeff
            else min(c["excess_coefficient"] for c in cases)
        ),
    }


def high(d, q):
    rows = []
    if d == 25:
        for grade in range(75, 98):
            rows.append(compare(d, 11, q, 3, 2, grade, weighted.schedule(q, grade)))
    else:
        require(d == 26, "late degree")
        for grade in range(d, d + 12):
            W, V, c, h, b, rho = late.schedule(d, q, grade)
            rows.append(compare(d, 11, q, 1, 1, grade, (W, V, c, b, rho, ((1, 1, h),))))
    return rows


def boundary():
    rows = []
    for d, grade in SPLIT:
        for q in (1, 2):
            W, V, c, order, H = 577460, 980545, 118635, 907750, 3420000
            Z = j.moments(W, V, c, ((3, 2, H),), 101)[0]
            Y = j.moments(W - 12, V - d, c - q, ((3, 2, H - grade),), 101)[0]
            rho = 99 * Y // (100 * (Z - Y))
            rows.append(
                compare(d, 12, q, 3, 2, grade, (W, V, c, order, rho, ((3, 2, H),)))
            )
    for grade in (50, 51, 52):
        b, W, V, c, H, rho = (
            j.LOW23 if grade == 52 else (320975, 215150, 338525, 45155, 794000, 4175)
        )
        rows.append(compare(22, 8, 1, 2, 1, grade, (W, V, c, b, rho, ((2, 1, H),))))
    return rows


def hankel():
    spec = (577460, 980545, 118635, 907750, 9494, ((1, 1, 1254000),))
    row = compare(25, 11, 2, 1, 1, 32, spec)
    require(row["marked"]["least_integer_marking"] == 722296513, "original crossing")
    for hits in (722296729, 722000000):
        n19 = 24 * D + hits - 7 - 18 * hits
        n18 = hits - n19
        require(
            min(n18, n19) > 0 and n18 * 18 + n19 * 19 == 24 * D + hits - 7, "histogram"
        )
        for case in row["coefficient"]:
            r = case["r"]
            need = n18 * max(0, (18 - r + 4) // 5) + (N - n18) * max(
                0, (19 - r + 4) // 5
            )
            require(need > case["cap"], "impossible zero-excess histogram")
    return row


def low_part():
    from scripts.probes.fourth_order_lists import fibre_low_weight as low

    seen = []

    def deferred(module, cutoff):
        # The actual grade comparisons are performed by boundary(). This
        # callback records the obligation for an independent assembly check.
        require(module is low and cutoff > 0, "reserved coefficient")
        seen.append(cutoff)

    with (
        patch.object(j, "reserved", deferred),
        patch.dict(
            low.fm.CERTIFICATES,
            {(6, (1,) * 19): [8335538506, -20166666667, 29000000000, 27777773, 0]},
        ),
        patch.object(low, "SOURCE8", tuple(4 * x for x in low.SOURCE8)),
        patch.object(j, "MOMENT_SOURCE", tuple(3 * x for x in j.MOMENT_SOURCE)),
    ):
        r = j.low_part(A)
        require(seen == [r["weight_eight_cutoff"]], "one reserved case")
        r["weight_eight_source"] = low.SOURCE8
        r["deferred_grades"] = [50, 51, 52]
        return r


def initial():
    """Refine primary cuts, recording the exact gaps for separate comparisons."""
    from scripts.probes.fourth_order_lists import initial_degree_bridge as bridge

    original = bridge.c.primary
    gaps = []
    extra = []

    def primary(w, d, grade, source, scope):
        if (w, d, grade) == (11, 31, 93):
            # Weight >=12 is already covered at these degrees. For actual
            # weight 11 this leaves exactly the two last-degree-31 cases.
            W, V, c = 120492, 188109, 24727
            for q in (1, 2):
                Z = kernel.dimensions(W, V, c)[0]
                Y = kernel.dimensions(W - w, V - d, c - q)[0]
                rho = 98 * Y // (100 * (Z - Y))
                args = (q, w, d, (140000, W, V, c), 23, rho)
                row = kernel.affine(*args)
                require(row == kernel.affine(*args, 100003), "extra degree 31")
                extra.append(row)
            d, grade = 32, 96
        if w == 12 and (d, grade) in SPLIT:
            # The moment loop still uses the old strict upper cutoff.
            # The missing actual grade is covered by boundary().
            gaps.append((w, d, grade))
            grade += 1
        return original(w, d, grade, source, scope)

    with patch.object(bridge, "A", A), patch.object(kernel, "primary", primary):
        report = bridge.verify("initial")
        with bridge.parameters():
            report["boundary"] = bridge.boundary_moments(section_limit=3)
    require(gaps == [(12, d, g) for d, g in SPLIT] and len(extra) == 2, "split cases")
    report["deferred_grades"] = gaps
    report["affine"].extend(extra)
    return report


def controls():
    """Independent small degree, multiplicity, and debit checks."""
    from itertools import product

    checked = 0
    for s in range(1, 5):
        for r in range(4):
            for orders in product(range(3), repeat=3):
                for e in range(4):
                    budget = sum(orders) - e
                    if budget < 0:
                        continue
                    for credit in range(4):
                        for price in range(credit + 1):
                            costs = [5 * g - g * g for g in range(r + 2 * (s + 1) + 1)]
                            v = [
                                max(0, (g - r + s) // (s + 1))
                                for g in range(len(costs))
                            ]
                            intercept = max(c - price * k for c, k in zip(costs, v))
                            worst = sum(
                                max(costs[: r + (s + 1) * k + 1]) for k in orders
                            )
                            require(
                                worst <= 3 * intercept + price * budget + credit * e,
                                "small coefficient price",
                            )
                            checked += 1
    require(
        pairs(25, 11, 3, 2, 88) == [(22, 11), (24, 8)] and not pairs(25, 11, 3, 2, 96),
        "maximizer census",
    )
    return checked


def verified(rows):
    for row in rows:
        require(
            row["surplus"] > 0
            and row["excess_coefficient"] >= 0
            and row["endpoint"] <= A
            and 0 < row["charge"] < R,
            "strict signed comparison",
        )
    return rows


def combine(
    results, *, moment_lengths=(6, 96, 11, 11), weight_lengths=(8, 29),
    degree25_crossings=None, degree26_sections=2, tail_charge=127110128484454237290527377266578964530,
):
    from scripts.probes.fourth_order_lists import combined_722349 as prior

    if degree25_crossings is None:
        degree25_crossings = (722279131, A)
    universe = set(kernel.TERMINAL)
    require(
        len(universe) == 268 and universe == set(prior.outer.old.ref.rs.TERMINAL),
        "independent terminal inventories",
    )
    require(
        prior.outer.old.ref.rs.ap.A == 722000000 <= A
        and prior.outer.old.ref.REMAINING == R == kernel.REMAINING < kernel.BUDGET,
        "residual marking and reserve",
    )
    bills = {}

    def add(key, bill, lane):
        require(
            key in universe and key not in bills and type(bill) is int and 0 < bill < R,
            ("charge and partition", key, lane),
        )
        bills[key] = (bill, lane)

    boundary_rows = verified(results["boundary"])
    supplemental = {(r["w"], r["degree"], r["grade"], r["q"]): r for r in boundary_rows}
    require(len(supplemental) == len(boundary_rows) == 2 * len(SPLIT) + 3, "split and reserved grades")
    initial_rows = results["initial"]
    require(initial_rows["hits"] == A, "initial marking")
    require(
        [(r["d"], r["sections"]) for r in initial_rows["boundary"]]
        == [(25, 3), (26, degree26_sections), (27, 2)],
        "weight-twelve section census",
    )
    for key in sorted(universe):
        _, w, d = key
        charges = [
            r["charge"] for r in initial_rows["primary"] if w >= r["w"] and d >= r["d"]
        ]
        if charges:
            add(key, min(charges), "primary")
    for r in initial_rows["affine"]:
        add((r["q"], r["w"], r["d"]), r["charge"], "boundary affine")
    for r in initial_rows["upper_boundary"]:
        for q in r["q"]:
            add((q, r["w"], r["d"]), r["charge"], "upper weights")
    for r in initial_rows["boundary"]:
        d = r["d"]
        for q in r["q"]:
            charge = r["population_bound"]
            for w, degree, g in initial_rows["deferred_grades"]:
                if d == degree:
                    charge = max(charge, supplemental.pop((w, d, g, q))["charge"])
            add((q, 12, d), charge, "boundary twelve")
    tail = universe - bills.keys()
    require(
        len(tail) == 68 and tail == set(initial_rows["remaining"]),
        "complement of initial cuts",
    )
    low = results["low"]
    require(low["agreements"] == A and low["remaining_population"] == R, "low marking")
    require(
        tuple(r[-1] for r in low["refined_moments"]) == moment_lengths,
        "refined moment section census",
    )
    require(
        [r[-1] for r in low["fibre_states"]] == [3581, 7849, 43, 4994],
        "refined fibre census",
    )
    require(
        tuple(len(low["weight_eight_schedules"][str(d)]) for d in (21, 22)) == weight_lengths,
        "weight-eight section census",
    )
    for q, w, d, bill in low["charges"]:
        if (q, w, d) in tail:
            if (q, w, d) == (1, 8, 22):
                for g in low["deferred_grades"]:
                    bill = max(bill, supplemental.pop((w, d, g, q))["charge"])
            add((q, w, d), bill, "low weights")
    require(not supplemental, "all split rows used")
    for r in results["early"]["rows"]:
        require(not r["failed"] and r["agreements"] == A, "early marking")
        for q in (1, 2):
            add((q, 11, r["degree"]), r["charge"], "early eleven")
    for d in (25, 26):
        for q in (1, 2):
            rows = verified(results[f"{d}-{q}"])
            grades = range(75, 98) if d == 25 else range(26, 38)
            require(
                [(r["degree"], r["q"], r["grade"]) for r in rows]
                == [(d, q, g) for g in grades],
                "grade census",
            )
            require(
                sum(len(r["coefficient"]) for r in rows) == (52 if d == 25 else 78),
                "maximizing pair census",
            )
            crossing = {
                (25, 1): degree25_crossings[0],
                (25, 2): degree25_crossings[1],
                (26, 1): 722265293,
                (26, 2): 722265231,
            }
            require(
                max(r["endpoint"] for r in rows) == crossing[d, q], "component crossing"
            )
            if d == 25:
                require(
                    rows[13]["marked"]["least_integer_marking"]
                    > A
                    >= rows[13]["endpoint"],
                    "coefficient improvement at grade 88",
                )
            add((q, 11, d), max(r["charge"] for r in rows), "priced eleven")
    # Use the proved lower-marking results for the unchanged degrees.
    for d, threshold in ((27, 722217895), (28, 722196638)):
        require(A >= threshold, "inherited affine crossing")
        for q in (1, 2):
            adds = []
            for grade in range(d, d + 12):
                W, V, *_ = late.schedule(d, q, grade)
                adds.append(kernel.charge(d, 11, V, W))
            add((q, 11, d), max(adds), "inherited affine")
    for d, sections in ((22, 5), (23, 5), (24, 6)):
        bill = kernel.charge(d, 12, sections * 429120, sections * 235968) + 2 * d
        for q in (1, 2):
            add((q, 12, d), bill, "inherited twelve")
    require(bills.keys() == universe, "all 268 terminal triples")
    from collections import Counter

    counts = Counter(name for _, name in bills.values())
    require(
        counts
        == {
            "primary": 170,
            "boundary affine": 16,
            "upper weights": 8,
            "boundary twelve": 6,
            "low weights": 48,
            "early eleven": 6,
            "priced eleven": 4,
            "inherited affine": 4,
            "inherited twelve": 6,
        },
        "disjoint census",
    )
    summary = {
        "agreements": A,
        "safe": N - A,
        "first_failure_at_least": N - A + 1,
        "gain_over_joint_boundary": j.HITS - A,
        "inventory": len(bills),
        "partition": counts,
        "maximum_charge": max(b for b, _ in bills.values()),
        "largest_tail": max(bills[key][0] for key in tail),
        "reserve": R,
    }
    require(
        summary["maximum_charge"] == 135716351763242027709850028243660800000
        and summary["largest_tail"] == tail_charge,
        "maximum published charges",
    )
    print("VERIFIED", summary, flush=True)
    return {
        "summary": summary,
        "bills": [[*k, *bills[k]] for k in sorted(bills)],
        "results": results,
    }


PIECES = (
    "low",
    "initial",
    "25-1",
    "25-2",
    "26-1",
    "26-2",
    "boundary",
    "early",
    "hankel",
)


def part(label):
    require(__debug__, "inherited checks require enabled assertions")
    j.memory_limit()
    if label == "initial":
        return label, initial()
    if label == "low":
        return label, low_part()
    if label == "early":
        from scripts.probes.fourth_order_lists import combined_722298 as baseline

        with patch.object(baseline, "HITS", A):
            return label, baseline.part(label)
    if label == "boundary":
        return label, verified(boundary())
    if label == "hankel":
        return label, hankel()
    d, q = map(int, label.split("-"))
    return label, verified(high(d, q))


def main():
    parser = argparse.ArgumentParser(description=__doc__, allow_abbrev=False)
    parser.add_argument("--jobs", type=int, choices=range(1, 5), default=1)
    parser.add_argument("--component", choices=PIECES + ("controls",))
    parser.add_argument("--report", type=Path)
    args = parser.parse_args()
    require(__debug__, "inherited checks require enabled assertions")
    require(6 * A >= N and 10 * (A - D - 1) >= N, "geometric guards")
    if args.component == "controls":
        result = {"small_prices": controls(), "inherited": j.controls()}
    elif args.component:
        result = part(args.component)[1]
    else:
        checks = controls()
        with get_context("spawn").Pool(args.jobs, maxtasksperchild=1) as pool:
            result = combine(dict(pool.imap_unordered(part, PIECES, chunksize=1)))
        result["small_prices"] = checks
    if args.report:
        from scripts.probes.fourth_order_lists.affine_multigrade import json_default

        args.report.write_text(
            json.dumps(result, default=json_default, indent=2) + "\n"
        )


if __name__ == "__main__":
    main()
