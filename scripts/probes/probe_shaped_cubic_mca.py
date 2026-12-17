#!/usr/bin/env python3
"""Replay the four ShapedCubicMca certificates.

The Lean proof is uniform in the field. This supplementary check matches
the declared support shapes, covers and parent choices to the exact
combinatorial counts. Optional elimination uses a single large prime.
"""

import argparse
from itertools import groupby
from pathlib import Path
import re

from probe_cubic_parent_mca import N, PROFILES as OLD, profile, check_source_text
from probe_positive_jet_mca import charges

PROFILES = [
    {
        "A": 739067953,
        "B": 27156214895657001667180,
        "C2": 68555419875303,
        "C3": 20824,
        "H": 1077,
        "L": 547010722,
        "W": 19,
        "charge": 154009422924029208887395367025441870957,
        "cs": [61, 61, 61, 61, 61, 61, 61, 61, 61],
        "dim": 81098425470576,
        "fs": [19, 17, 15, 13, 11, 9, 7, 5, 2],
        "m": 45,
        "rank": 75223,
        "rate": 2,
        "surplus": 10637763,
    },
    {
        "A": 497045689,
        "B": 16408119104179223438078,
        "C2": 110570340441823,
        "C3": 66736,
        "H": 1464,
        "L": 281342934,
        "W": 25,
        "charge": 154069792976250000748852617154900312980,
        "cs": [75, 75, 75, 75, 75, 75, 75, 75, 75, 74, 74, 74],
        "dim": 99430453437461,
        "fs": [25, 23, 21, 19, 17, 15, 13, 11, 9, 7, 5, 3],
        "m": 41,
        "rank": 92004,
        "rate": 4,
        "surplus": 470670125,
    },
    {
        "A": 334311779,
        "B": 9694620405029828371074,
        "C2": 174920805902423,
        "C3": 210150,
        "H": 1933,
        "L": 146217681,
        "W": 31,
        "charge": 154029343339817768028128755026404335540,
        "cs": [98, 98, 98, 98, 98, 98, 98, 98, 98, 97, 97, 97, 97],
        "dim": 119142685147636,
        "fs": [31, 29, 27, 25, 23, 21, 19, 17, 14, 11, 8, 5, 2],
        "m": 40,
        "rank": 109984,
        "rate": 8,
        "surplus": 582772917,
    },
    {
        "A": 225564534,
        "B": 5333721010020730187677,
        "C2": 261570956452592,
        "C3": 625424,
        "H": 2306,
        "L": 77289513,
        "W": 39,
        "charge": 154030329905968645240882858740984564223,
        "cs": [129, 129, 129, 129, 129, 129, 129, 128, 128, 128, 127, 127, 125, 125, 125],
        "dim": 143451616737405,
        "fs": [37, 36, 35, 33, 31, 28, 25, 22, 19, 16, 13, 10, 7, 4, 1],
        "m": 39,
        "rank": 132034,
        "rate": 16,
        "surplus": 2730032738,
    },
]


def cap_rule(i, cs):
    groups = [(k, len(list(g))) for k, g in groupby(cs)]
    rule = f"| {i}, " + ("b" if len(groups) > 1 else "_") + " => "
    n = 0
    for k, c in groups[:-1]:
        n += c
        rule += f"if b < {n} then {k} else "
    return rule + str(groups[-1][0])


def checked_profiles():
    check_source_text()
    src = (
        Path(__file__).resolve().parents[2]
        / "ArkLib/Research/ProximityGap/Frontier/ShapedCubicMca.lean"
    )
    text = src.read_text()
    rows = re.findall(r"^\s*\|\s*(\d+)\s*=>\s*⟨([\d,\s]+)⟩", text, re.MULTILINE)
    assert len(rows) == len(PROFILES) == len(OLD)
    assert (
        "def safe : Fin 4 → ℕ := !" + str([N - d["A"] for d in PROFILES]).replace(" ", "") in text
    )
    assert (
        "def top : Fin 4 → ℕ := !" + str([len(d["fs"]) - 1 for d in PROFILES]).replace(" ", "")
        in text
    )
    for i, data in enumerate(PROFILES):
        d = data.copy()
        k = N // d["rate"]
        assert d["rate"] == OLD[i]["rate"] == 2 ** (i + 1)
        fields = [
            d["A"],
            k,
            d["m"],
            d["W"],
            d["cs"][0],
            d["H"],
            d["L"],
            d["rank"],
            d["dim"],
            d["C3"],
            d["C2"],
            d["B"],
        ]
        ix, values = rows[i]
        assert int(ix) == i and list(map(int, values.split(","))) == fields
        assert charges(k, d["A"], d["H"], d["L"]) == (d["C3"], d["C2"], d["B"])
        assert "  " + cap_rule(i, d["cs"]) in text.splitlines()
        assert len(d["fs"]) == len(d["cs"])
        assert f"| {i}, b => " + str(d["fs"]).replace(" ", "") + ".getD b 0" in text
        if i < 2:
            for field in ("m", "W", "fs"):
                assert d[field] == OLD[i][field]
            for name in ("parent", "topCut"):
                assert f"| {i}, _, _ => CubicParentMca.{name} {i} t z" in text
            d["covers"] = OLD[i]["covers"]
            d["parents"] = OLD[i]["parents"]
        else:
            d["covers"] = [
                list(map(int, r))
                for r in re.findall(rf"^  \| {i}, (\d+), (\d+) => (\d+)$", text, re.MULTILINE)
            ]
            d["parents"] = [
                [int(t), int(z), *map(int, p.split(","))]
                for t, z, p in re.findall(
                    rf"^  \| {i}, (\d+), (\d+) => some \(([0-9,]+)\)$", text, re.MULTILINE
                )
            ]
        for key, n in (("covers", [20, 44, 29, 59][i]), ("parents", [37, 50, 53, 108][i])):
            assert len(d[key]) == len({tuple(r[:2]) for r in d[key]}) == n
        yield d


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument(
        "--all-ranks",
        action="store_true",
        help="also check all nonempty block ranks with python-flint modulo 2^61 - 1",
    )
    args = parser.parse_args()
    for i, d in enumerate(checked_profiles()):
        profile(d, N - OLD[i]["A"], args.all_ranks)
    print("PASS. All support choices, row counts, budgets and adjacent profile checks agree.")


if __name__ == "__main__":
    main()
