"""Match every Lean boundary table against a fresh complete replay report.

Run the full probe first. This checks transcription, not the truth of an
arbitrary supplied JSON report; Lean separately checks the finite inequalities.
"""

import argparse
import json
import re
from pathlib import Path


def require(ok, message):
    if not ok:
        raise ArithmeticError(message)


def verify(report):
    root = Path(__file__).resolve().parents[2]
    source = (root / "ArkLib/Research/ProximityGap/Frontier/JointBoundaryList.lean").read_text()
    low = report["checks"]["low"]
    require(report["summary"]["agreements"] == 722283000, "marking")
    entries = definitions = 0

    def table(name, values, scalar="ℤ"):
        nonlocal entries, definitions
        pattern = rf"def {name} \(r : ℕ\) : {scalar} :=\n  match r with\n((?:  \| [^\n]+\n)+)"
        match = re.search(pattern, source)
        require(match is not None, ("table missing", name))
        expected = "".join(
            f"  | {i if i < len(values) - 1 else '_'} => {v}\n" for i, v in enumerate(values)
        )
        require(match[1] == expected, ("table transcription", name))
        entries += len(values)
        definitions += 1

    def constant(name, value):
        nonlocal definitions
        require(f"def {name} : ℚ := {value}\n" in source, ("constant transcription", name))
        definitions += 1

    cuts = low["graded_cutoffs"]
    require([r["grade"] for r in cuts] == [50, 51, 52], "cut grades")
    raw = [r["raw"] for r in cuts]
    for i, r in enumerate(raw):
        require(len(r["costs"]) == 31, "complete cutoff contacts")
        table(f"cutCost{i}", r["costs"])
    table("cutLeft", [r["left"] for r in raw])
    table("cutSigma", [r["excess_coefficient"] for r in raw])
    table("cutMax", [max(r["costs"]) for r in raw])
    table("cutoff", [r["cutoff"] for r in cuts])
    rows = low["joint_reserved"]
    A, D, N = 722283000, 536870911, 1073741824
    require([r["grade"] for r in rows] == [50, 51, 52], "direct grades")
    left = [
        265500 * A * (r["Z"] - r["Y"])
        - D * (r["T"] - r["Tprime"])
        + r["U"]
        - r["Uprime"]
        + (21 * D - 8) * r["Y"]
        for r in rows
    ]
    table("directLeft", left, "ℚ")
    for name, key in [
        ("directY", "Y"),
        ("directSlope", "slope"),
        ("directOffset", "offset"),
        ("directMargin", "surplus"),
    ]:
        table(name, [r[key] for r in rows], "ℚ")
    for r, L in zip(rows, left, strict=True):
        require(
            r["surplus"]
            == 16 * L
            - N * (16 * r["offset"] + 162 * r["slope"])
            - 156 * D * r["slope"]
            - (38 * r["slope"] - 16 * r["Y"]) * (r["cutoff"] + D),
            "direct margin formula",
        )
    mark = low["joint_affine23"]
    raw = mark["raw"]
    require(mark["price_den"] == 1 and len(raw["costs"]) == 32, "marked data shape")
    table("markedCost", raw["costs"], "ℚ")
    for name, value in [
        ("markedPrice", mark["price_num"]),
        ("markedMax", mark["maximum"]),
        ("markedTilted", mark["tilted"]),
        ("markedY", raw["Y"]),
        ("markedOrderPrice", raw["rho"] * raw["z"]),
    ]:
        constant(name, value)
    expected = (
        f"def markedSource (A e : ℚ) : ℚ :=\n  "
        f"{raw['left'] + raw['rho'] * raw['z'] * (23 * D - 8 + A - D + 4)} +\n"
        f"    (A - 722283000) * {raw['order'] * raw['z']} + e * markedY\n"
    )
    require(expected in source, "marked source transcription")
    formula = (
        f"markedMargin A e = {mark['surplus']} +\n"
        f"      (A - 722283000) * {mark['denominator']} + e * {mark['excess_coefficient']}"
    )
    require(formula in source, "marked margin transcription")
    require(
        max(r[-1] for r in low["charges"]) == 42811397440944656309656790259924165170,
        "low population transcription",
    )
    require(
        report["summary"]["largest_bound"] == 135716351763242027709850028243660800000,
        "whole population transcription",
    )
    print(
        "VERIFIED Lean transcription",
        entries,
        "table entries;",
        definitions,
        "table/constant definitions; source and margin formulas; population bounds",
    )


def main():
    parser = argparse.ArgumentParser(description=__doc__, allow_abbrev=False)
    parser.add_argument("report", type=Path)
    args = parser.parse_args()
    verify(json.loads(args.report.read_text()))


if __name__ == "__main__":
    main()
