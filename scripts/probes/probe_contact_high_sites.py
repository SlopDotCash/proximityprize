#!/usr/bin/env python3
"""Exact half-rate list comparison at 722279157 hits.

Run as a module. The geometry is in contact-high-sites.md. Each component
is isolated because the inherited count engines use marking-dependent caches.
"""

import argparse
import json
import re
from functools import partial
from itertools import product
from math import comb
from multiprocessing import get_context
from pathlib import Path
from unittest.mock import patch

from scripts.probes import probe_coefficient_list as base
from scripts.probes.fourth_order_lists import fibre_low_weight as low
from scripts.probes.fourth_order_lists import initial_degree_bridge as bridge
from scripts.probes.fourth_order_lists.affine_multigrade import json_default

A = 722279157
N, D, require = base.N, base.D, base.require
SPLIT = ((25, 95), (26, 93), (27, 88))
TARGET = (6, (1,) * 11 + (2,) * 3)
PRICE = [
    9551223119,
    -22699753186,
    30132074306,
    39283201,
    42598653,
    256916702,
    73608151,
    94993459,
]
schedule = base.weighted.schedule


def retuned(q, grade):
    w, v, c, b, rho, caps = schedule(q, grade)
    if (q, grade) == (2, 87):
        b, rho = 907130, 9505
    return w, v, c, b, rho, caps


def chart_control():
    """Audit both homogeneous slices by actual monomial substitution."""
    seen = {}
    # A term initially below degree 24 cannot contribute since each
    # translated factor contributes at most one free variable.
    for t in (24, 25):
        for alpha in product(range(12), range(6), range(4), range(3)):
            x = sum(alpha)
            w = sum(i * z for i, z in enumerate(alpha, 1))
            if 3 * t + 2 * x > 87 or w > 11:
                continue
            # Obtain degree 24 by choosing 24-x copies of T U₀.
            k = 24 - x
            for shifts in product(*(range(z + 1) for z in alpha)):
                order = k + sum(shifts)
                if order > 18 or (order == 18 and x == 7):
                    # The length-seven coefficients have already vanished
                    # identically when taking the second slice.
                    continue
                require(not any(shifts), "unshifted positive jets")
                coeff = comb(t - x, k)
                seen.setdefault((order, alpha), []).append((t, coeff))
    for (order, alpha), terms in seen.items():
        expected = [(24, 1)] if order == 17 else [(24, 1), (25, 19)]
        require(
            sum(alpha) == 24 - order and terms == expected, "free chart coefficient"
        )
    counts = [sum(i == r for i, _ in seen) for r in (17, 18)]
    require(all(counts), "both coefficient layers")
    return counts


def high_sites():
    """Retain the original grade-87 support as a separate rational-branch test."""
    controls = []
    require(base.pairs(25, 11, 3, 2, 87) == [(23, 9), (25, 6)], "two maximizing pairs")
    for q, expected in [(1, 722277493), (2, 722278593)]:
        trial = base.compare(25, 11, q, 3, 2, 87, schedule(q, 87))
        row = trial["raw"]
        costs = row["costs"]
        price = min(row["excess_coefficient"], max(costs) - max(costs[:19]))
        require(
            price > 0 and all(c + price <= max(costs) for c in costs[:19]),
            "low contacts",
        )
        value = row["left"] - N * max(costs) + price * (A - D)
        slope = row["denominator"] + price
        require(
            value > 0 and 0 < value + (expected - A) * slope <= slope,
            "rational-branch crossing",
        )
        controls.append(
            {
                "q": q,
                "price": price,
                "surplus": value,
                "slope": slope,
                "crossing": expected,
            }
        )
    print("rational branch", controls, flush=True)
    return controls


def moment_control():
    """Compare both prices on the same 7849 states and the same source."""
    source = tuple(3 * x for x in base.j.MOMENT_SOURCE)
    args = low.cd.source(source, A)
    mass = low.cd.mass(source, 23, 9, 1, 81)
    sizes = []
    for price in [low.fm.CERTIFICATES[TARGET], PRICE]:
        B, Q, count = low.fm.row(*TARGET, price, A)
        require(count == 7849, "complete marked fibre")
        seq = low.cd.schedule(args, [(B, Q)], mass, A, source[0])
        require(seq and seq[-1][1] == 0, "strict finite descent")
        sizes.append(len(seq))
    require(sizes == [122, 7], "prior price crosses the section limit")
    print("sections at fixed marking", sizes, flush=True)
    return sizes


def part(label):
    with (
        patch.object(base, "A", A),
        patch.object(base, "SPLIT", SPLIT),
        patch.object(base.weighted, "schedule", retuned),
        patch.dict(low.fm.CERTIFICATES, {TARGET: PRICE}),
        patch.object(
            bridge,
            "signed_squarefree",
            partial(bridge.signed_squarefree, last_cap=15784),
        ),
    ):
        return base.part(label)


def combine(results):
    row = results["25-2"][12]
    require(
        row["grade"] == 87 and row["marked"]["active_contacts"] == [18, 19],
        "limiting orders",
    )
    source = (
        Path(__file__).resolve().parents[2]
        / "ArkLib/Research/ProximityGap/Frontier/ContactHighSites.lean"
    ).read_text()
    literal = source.split("def losses", 1)[1].split("![", 1)[1].split("]", 1)[0]
    costs = row["raw"]["costs"]
    require(
        len(costs) == 37
        and [int(n) for n in re.findall(r"\d+", literal)]
        == [max(costs) - c for c in costs],
        "37 Lean contact losses",
    )
    require(
        (
            row["raw"]["left"],
            row["raw"]["denominator"],
            max(costs),
            row["raw"]["excess_coefficient"],
        )
        == (
            3744091367535636286392435322167981100,
            13060046625495500754186565500,
            3486964918102668005535514894,
            1112772824205867074192004,
        ),
        "signed inputs",
    )
    marked = row["marked"]
    require(
        (marked["price_num"], marked["price_den"]) == (74957251778249348985761, 1),
        "binding dual price",
    )
    require(0 < marked["surplus"] <= marked["denominator"], "preceding marking fails")
    require(
        [r[-1] for r in results["low"]["refined_moments"]] == [6, 7, 11, 11],
        "moment sizes",
    )
    with patch.object(base, "A", A), patch.object(base, "SPLIT", SPLIT):
        return base.combine(
            results,
            moment_lengths=(6, 7, 11, 11),
            weight_lengths=(8, 34),
            degree26_sections=3,
            tail_charge=28012746756953663994098525888308147248,
        )


def main():
    parser = argparse.ArgumentParser(description=__doc__, allow_abbrev=False)
    parser.add_argument("--jobs", type=int, choices=range(1, 5), default=1)
    parser.add_argument("--component", choices=base.PIECES + ("controls",))
    parser.add_argument("--report", type=Path)
    args = parser.parse_args()
    require(__debug__, "enable inherited arithmetic checks")
    require(6 * A >= N and 10 * (A - D - 1) >= N, "geometric guards")
    if args.component and args.component != "controls":
        result = part(args.component)[1]
    else:
        with patch.object(base, "A", A):
            check = {
                "small": base.controls(),
                "chart": chart_control(),
                "coefficient": high_sites(),
                "moment": moment_control(),
            }
        result = check
        if not args.component:
            with get_context("spawn").Pool(args.jobs, maxtasksperchild=1) as pool:
                result = combine(
                    dict(pool.imap_unordered(part, base.PIECES, chunksize=1))
                )
            result["controls"] = check
    if args.report:
        args.report.write_text(
            json.dumps(result, default=json_default, indent=2) + "\n"
        )


if __name__ == "__main__":
    main()
