"""Half-rate joint LIST at 722,278,157 hits, combining two contact arguments.

Run as a module with assertions enabled. This checks the numerical part of
the written proof in content-high-sites.md, not the geometric reduction.
"""

import argparse
import json
from multiprocessing import get_context
from pathlib import Path
from unittest.mock import patch

from scripts.probes import probe_contact_high_sites as prior
from scripts.probes.fourth_order_lists import content_reserve_half as reserve
from scripts.probes.fourth_order_lists import content_reserve_audit as audit

A = 722278157
N, D, require = prior.N, prior.D, prior.require
base = prior.base
c = prior.bridge.c
E = 2 * D - (A - D + 4)
GRADE87 = {1: (117135, 907472, 9523), 2: (115135, 907130, 9505)}


def schedule(q, grade):
    if grade != 87:
        return prior.schedule(q, grade)
    cap, order, rho = GRADE87[q]
    return 577460, 979545, cap, order, rho, ((3, 2, 3448000),)


def slope_two():
    """At grade at least 93, excess E allows a slope of two."""
    spec = c.GRADE_SPEC
    c.source_guards(spec, A)
    require(0 < E < N and 2 * D <= A - D + 4 + E, "large-excess slope")
    args = spec[:4], 25, 12, [(3, 2, spec[-1], 93)], 2, 1
    row = reserve.compare(*args, 101, A)
    require(row == reserve.compare(*args, 100003, A), "two cone specializations")
    require(row[0] == 384266, "large-excess margin")
    require(c.charge(25, 12, spec[2], spec[1]) < base.R, "cofactor charge")
    return row


def squarefree(*, last_cap):
    """The full-degree coefficient pays no missing-degree cost."""
    primary = slope_two()
    require(c.A == A and last_cap == 15784, "marking and source")
    m, W, V, H = 100000, 78696, 137768, 485330
    c.source_guards((m, W, V, last_cap, H), A)
    require(m > 37 and W <= c.SPEC[1] and V <= c.SPEC[2], "support containment")
    r, group = 9, (1,) * 16
    M, v = c.M, 32207204
    require(r + sum(group) == 25 and 30 * v <= M, "degree and height")
    states = c.states(r, group, -1, 0)
    require(max(g for g, h, _ in states if not h) == 16, "unit content")
    # Also check the uncompressed states via the independent packet enumeration.
    full = set(audit.rows(16, (9, 5, 3, 2, 2, 1, 1, 1, 1)))
    require(len(states) == 4814 and len(full) == 6857, "Newton census")
    rows = []
    for q in (1, 2):
        for grade in (93, 94):
            data = []
            for k in (101, 100003):
                Z, T, U = c.dimensions(W, V, last_cap, H, k)
                inner = W - 12, V - 25, last_cap - q, H - grade
                Y, P, Q = c.dimensions(*inner, k)
                R = c.rank(m, W, V, last_cap, H, k)
                rr = c.rank(m, *inner, k)
                z = rr - c.rank(m - 1, *inner, k)
                require(0 < z <= Y, "content price")
                F0 = (
                    m * A * (Z - Y) - D * (T - P) + U - Q + (25 * D - 12) * Y
                    - N * (R - rr)
                )
                data.append((Z, T, U, Y, P, Q, R, rr, z, F0))
            require(data[0] == data[1], "signed specializations")

            def debit(g, h, charges):
                return c.ceil(c.F(M * z * g, Y)) - M * h - v * charges[0]

            b = max(debit(*s) for s in states)
            b0 = max(debit(*s) for s in states if not s[1])
            require(0 <= b0 <= b, "unit saving")
            require(
                all(
                    M * z * g <= Y * (M * h + v * C + (b if h else b0))
                    for g, h, C in full
                ),
                "independent Newton inequalities",
            )
            raw = M * F0 - Y * (240 * D * v + N * b)
            gain = Y * (N - E) * (b - b0)
            margin = (raw + gain) // (M * Y)
            require(margin > 0 and (raw < 0) == (grade == 94), "content correction")
            rows.append(
                dict(
                    q=q, grade=grade, margin=margin, raw_floor=raw // (M * Y),
                    b=b, b0=b0, primary=primary, counts=data[0],
                )
            )
    print("PASS content", [(x["q"], x["grade"], x["margin"]) for x in rows], flush=True)
    return rows


def part(label):
    original = c.fc.comparison

    def comparison(spec, hits, d, w, grade, a, b, k):
        if (d, w, grade) == (27, 12, 89):
            require(hits == A and (a, b) == (1, 3), "height branch")
            a, b = 10, 29
        return original(spec, hits, d, w, grade, a, b, k)

    with (
        patch.object(prior, "A", A),
        patch.object(prior, "retuned", schedule),
        patch.object(prior.bridge, "signed_squarefree", squarefree),
        patch.object(c.fc, "comparison", comparison),
    ):
        _, result = prior.part(label)
    if label == "initial":
        grade = result["boundary"][2]["grade"]
        require(
            (grade["d"], grade["grade"], grade["margin"]) == (27, 89, 1054),
            "degree 27 height cut",
        )
        grade["height_slope"] = [10, 29]
    return label, result


def verify_grade(q, row):
    raw, marked = row["raw"], row["marked"]
    cap, b, rho = GRADE87[q]
    require(
        row["grade"] == 87
        and (raw["order"], raw["rho"]) == (b, rho)
        and tuple(raw["source"][:3]) == (577460, 979545, cap)
        and tuple(map(tuple, raw["source"][3])) == ((3, 2, 3448000),)
        and (raw["w"], raw["d"], raw["q"]) == (11, 25, q),
        "degree 25 source",
    )
    costs = raw["costs"]
    require(len(costs) == 37, "all contact orders")
    p = costs[19] - costs[18]
    require(0 < p <= raw["excess_coefficient"], "price")
    for g, cost in enumerate(costs):
        require(costs[19] - cost >= max(0, p * (19 - g)), "signed debit")
    surplus = raw["left"] - N * costs[19] + p * (18 * A - 24 * D + 7)
    slope = raw["denominator"] + 18 * p
    require(
        (p, 1, surplus, slope) == (
            marked["price_num"], marked["price_den"],
            marked["surplus"], marked["denominator"],
        ) and surplus > 0,
        "separant rebate",
    )


def combine(results):
    for q in (1, 2):
        verify_grade(q, results[f"25-{q}"][12])
    rows = results["initial"]["boundary"][0]["signed"]
    require(
        [r["margin"] for r in rows] == [90760137, 89231595, 90734567, 89206024],
        "signed floors",
    )
    with patch.object(base, "A", A), patch.object(base, "SPLIT", prior.SPLIT):
        return base.combine(
            results, degree25_crossings=(722277852, 722277015),
            moment_lengths=(6, 7, 11, 12),
            weight_lengths=(8, 49),
            degree26_sections=3,
            tail_charge=28012746756953663994098525888308147248,
        )


def controls():
    """Replay only the new support, slope and unit-content calculations."""
    with patch.object(base, "A", A):
        for q in (1, 2):
            verify_grade(q, base.compare(25, 11, q, 3, 2, 87, schedule(q, 87)))
    with patch.object(prior.bridge, "A", A), prior.bridge.parameters():
        rows = squarefree(last_cap=15784)
    old = c.fc.comparison(c.GRADE_SPEC, A, 27, 12, 89, 1, 3, 101)
    for key in (101, 100003):
        new = c.fc.comparison(c.GRADE_SPEC, A, 27, 12, 89, 10, 29, key)
        require((old[-1], new[-1]) == (-20415, 1054), "height cut comparison")
    print("PASS slope comparison", old[-1], new[-1], flush=True)
    return rows


def main():
    parser = argparse.ArgumentParser(description=__doc__, allow_abbrev=False)
    parser.add_argument("--jobs", type=int, choices=range(1, 5), default=1)
    parser.add_argument("--component", choices=base.PIECES + ("controls",))
    parser.add_argument("--report", type=Path)
    args = parser.parse_args()
    require(__debug__, "enable inherited arithmetic checks")
    require(6 * A >= N and 10 * (A - D - 1) >= N, "geometric guards")
    if args.component == "controls":
        result = controls()
    elif args.component:
        result = part(args.component)[1]
    else:
        with get_context("spawn").Pool(args.jobs, maxtasksperchild=1) as pool:
            result = combine(dict(pool.imap_unordered(part, base.PIECES, chunksize=1)))
    if args.report:
        args.report.write_text(json.dumps(result, default=prior.json_default, indent=2) + "\n")


if __name__ == "__main__":
    main()
