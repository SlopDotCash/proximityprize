"""Match all new Lean tables to a fresh retained-boundary replay.

This checks transcription and independent integer formulas. It does not turn
an arbitrary JSON report into evidence: run the complete replay first.
"""

import argparse
import json
import re
from collections import Counter
from pathlib import Path
from scripts.probes import probe_retained_boundary as b
from scripts.probes.fourth_order_lists import fibre_moments as fm


def verify(report):
    b.require(report["summary"]["agreements"] == b.HITS, "report marking")
    source = (
        Path(__file__).resolve().parents[2]
        / "ArkLib/Research/ProximityGap/Frontier/RetainedBoundaryList.lean"
    ).read_text()
    checked = set()
    entries = 0

    def table(name, values, typ="ℤ"):
        nonlocal entries
        pattern = rf"def {name} \(r : ℕ\) : {typ} :=\n  match r with\n((?:  \| [^\n]+\n)+)"
        found = re.search(pattern, source)
        expected = "".join(
            f"  | {i if i < len(values) - 1 else '_'} => {v}\n" for i, v in enumerate(values)
        )
        b.require(found is not None and found[1] == expected, ("Lean transcription", name))
        checked.add(name)
        entries += len(values)

    def integer(v):
        if isinstance(v, int):
            return v
        b.require(v["denominator"] == 1, "integer rational")
        return v["numerator"]

    rows = report["checks"]["hard"]["rows"]
    b.require(
        [(r["w"], r["r"], r["grade"]) for r in rows]
        == [(11, 6, 87), (11, 8, 92), (11, 9, 96), (12, 9, 94)],
        "hard inventory",
    )
    for i, r in enumerate(rows):
        costs = r["costs"]
        local = dict(r["local"])
        Y = r["Y"]
        M = 10**9
        b.require(len(costs) == r["d"] + r["w"] + 1 and costs[0] == 0, "complete exact debit array")
        b.require(list(sorted(local)) == list(range(max(local) + 1)), "compressed local domain")
        table("debit" + str(i), costs)
        table("credit" + str(i), [local[g] for g in range(max(local) + 1)])
        b.require(
            all(M * costs[g] <= Y * (r["intercept"] + v) for g, v in local.items()),
            "independent integer local inequality",
        )
        b.require(
            all(0 <= costs[g] - costs[g - 1] <= r["z"] for g in range(1, len(costs))),
            "rank increments",
        )
        b.require(
            all(
                costs[g + 1] - costs[g] <= costs[g] - costs[g - 1] for g in range(1, len(costs) - 1)
            ),
            "concave debit check",
        )
        m, W, V, c, H = r["support"]
        d, w = r["d"], r["w"]
        f = (
            m * b.HITS * (r["Z"] - Y)
            - b.D * (r["T"] - r["Tprime"])
            + r["U"]
            - r["Uprime"]
            + (d * b.D - w) * Y
            - b.N * (r["R"] - r["Rprime"])
        )
        b.require(f == r["f"], "independent coefficient surplus formula")
        groups = Counter(r["part"])
        lam = sorted(groups)
        ds = [groups[x] for x in lam]
        pairs = [(i, j) for i in range(len(ds)) for j in range(i, len(ds))]
        co = r["prices"]
        full = co[len(pairs) : -1]
        bill = b.D * sum(ds[i] * (ds[j] - (i == j)) * v for (i, j), v in zip(pairs, co))
        bill += (
            (b.N - b.HITS + b.D) * sum(full)
            + (d - r["r"] - sum(r["part"])) * b.D * M
            + b.N * r["intercept"]
        )
        b.require(
            bill == r["bill"] and (M * f - Y * bill) // (M * Y) == r["margin"] > 0,
            "independent height and margin formulas",
        )
    for i, drop in ((2, 820), (3, 339)):
        r = rows[i]
        Y = r["Y"]
        M = 10**9
        b.require(r["prices"][1] == 0, "fixed support has no marked full-fibre bill")
        gap = M * r["f"] - Y * r["bill"]
        slope = M * r["support"][0] * (r["Z"] - Y)
        b.require(
            gap - drop * slope > 0 >= gap - (drop + 1) * slope, "fixed support exact first marking"
        )
        b.require(gap - 13740 * slope < 0, "fixed support fails original 722236260 target")
    keys = {
        "mass": "Y",
        "intercept": "intercept",
        "sourceValue": "f",
        "totalBill": "bill",
        "margin": "margin",
        "sourceZ": "Z",
        "sourceT": "T",
        "sourceU": "U",
        "multT": "Tprime",
        "multU": "Uprime",
        "sourceRank": "R",
        "multRank": "Rprime",
    }
    for name, key in keys.items():
        table(name, [r[key] for r in rows])
    table("contactCap", [max(g for g, _ in r["local"]) for r in rows], "ℕ")
    table("sourceOrder", [r["support"][0] for r in rows])
    table("weight", [r["w"] for r in rows])
    primary = report["checks"]["primary"]["primary"]
    for name, key in [
        ("primarySurplus", "surplus"),
        ("primaryMass", "mass"),
        ("primaryMargin", "margin"),
    ]:
        table(name, [r[key] for r in primary])
    for r in primary:
        b.require(
            r["surplus"]
            == r["support"][0] * b.HITS * r["Z"] - b.D * r["P"] + r["U"] - b.N * r["rank"],
            "primary source formula",
        )
        b.require(
            (r["surplus"] + r["mass"] - 1) // r["mass"] - (b.HITS - b.D + 4) == r["margin"] > 0,
            "primary rounding",
        )
    pattern = (8, (1,) * 15)
    states = fm.states(*pattern)
    local = {}
    for g, h, cs in states:
        local[g] = min(local.get(g, 10**30), 10**9 * h + 35714285 * cs[0])
    b.require(sorted(local) == list(range(max(local) + 1)), "fifteen-root contact inventory")
    table("momentCredit", [local[g] for g in range(max(local) + 1)])
    for name, idx in [("momentC", 0), ("momentT", 1), ("momentQ", 2)]:
        table(name, [co[idx] for co in b.NEW_MOMENT_PRICES[pattern]])
    pattern = (6, (1,) * 19)
    states = fm.states(*pattern)
    prices = b.NEW_MOMENT_PRICES[pattern]
    keys = sorted({(g, cs[1]) for g, h, cs in states})
    table("meanContact", [g for g, I in keys])
    table("meanFull", [I for g, I in keys])
    for i, co in enumerate(prices):
        env = {}
        for g, h, cs in states:
            key = g, cs[1]
            v = 10**9 * h + co[3] * cs[0]
            env[key] = min(env.get(key, v), v)
        table("meanCredit" + str(i), [env[k] for k in keys])
        fm.row(*pattern, co, b.HITS, data=states)
    for name, idx in [("meanC", 0), ("meanT", 1), ("meanQ", 2), ("meanB", 4)]:
        table(name, [co[idx] for co in prices])
    low = report["checks"]["low"]
    cuts = low["graded_cutoffs"]
    direct = low["joint_reserved"]
    b.require([r["grade"] for r in cuts] == [50, 51, 52], "height grades")
    for i, cr in enumerate(cuts):
        table("heightCost" + str(i), cr["raw"]["costs"])
    for name, key in [
        ("heightLeft", "left"),
        ("heightSigma", "excess_coefficient"),
        ("heightMass", "Y"),
    ]:
        table(name, [cr["raw"][key] for cr in cuts])
    table("heightOrderPrice", [cr["raw"]["rho"] * cr["raw"]["z"] for cr in cuts])
    for name, key in [("heightPrice", "price"), ("heightMax", "maximum"), ("heightTilt", "tilted")]:
        table(name, [integer(cr["price"][key]) for cr in cuts])
    table("heightCut", [cr["cutoff"] for cr in cuts])
    for cr in cuts:
        raw = cr["raw"]
        pr = cr["price"]
        p = integer(pr["price"])
        s = raw["rho"] * raw["z"]
        b.require(0 <= s + p < raw["Y"], "joint height-price admissibility")
        b.require(
            pr["maximum"] == max(raw["costs"])
            and integer(pr["tilted"]) == max(v - p * g for g, v in enumerate(raw["costs"])),
            "height envelopes",
        )
        margin = (
            raw["left"]
            - (b.N - b.HITS) * pr["maximum"]
            - b.HITS * integer(pr["tilted"])
            - p * (21 * b.D + b.HITS - 4)
        )
        slope = raw["excess_coefficient"] - p
        cut = cr["cutoff"]
        b.require(
            margin + slope * cut > 0 >= margin + slope * (cut - 1), "exact integer height cutoff"
        )
    left = [
        265500 * b.HITS * (r["Z"] - r["Y"])
        - b.D * (r["T"] - r["Tprime"])
        + r["U"]
        - r["Uprime"]
        + (21 * b.D - 8) * r["Y"]
        for r in direct
    ]
    table("reservedLeft", left)
    for name, key in [
        ("reservedMass", "Y"),
        ("reservedSlope", "slope"),
        ("reservedOffset", "offset"),
        ("reservedSurplus", "surplus"),
    ]:
        table(name, [r[key] for r in direct])
    for r, L in zip(direct, left, strict=True):
        value = (
            16 * L
            - 156 * b.D * r["slope"]
            - b.N * (16 * r["offset"] + 162 * r["slope"])
            - (38 * r["slope"] - 16 * r["Y"]) * (r["cutoff"] + b.D)
        )
        b.require(value == r["surplus"] > 0, "reserved margin formula")
    all_tables = set(re.findall(r"def (\w+) \(r : ℕ\) : [ℤℕ] :=\n  match r with", source))
    b.require(
        checked == all_tables,
        ("all Lean tables accounted for", all_tables - checked, checked - all_tables),
    )
    b.require(
        max(x[3] for x in report["bounds"]) == 135716351763242027709850028243660800000,
        "largest production charge",
    )
    b.require(
        report["summary"]["safe_errors"] == 351491824
        and report["summary"]["gain_over_joint_boundary"] == 33000,
        "endpoint conversion",
    )
    print(
        "PASS retained-boundary transcription:",
        len(checked),
        "tables,",
        entries,
        "entries; independent formulas and price constraints",
    )


def main():
    parser = argparse.ArgumentParser(description=__doc__, allow_abbrev=False)
    parser.add_argument("report", type=Path)
    args = parser.parse_args()
    b.j.memory_limit()
    verify(json.loads(args.report.read_text()))


if __name__ == "__main__":
    main()
