#!/usr/bin/env python3
"""Check the graded interpolation counts and varying heights of ShiftedCubicMca.

The scalar prices below are computed with exact rationals. The optional
modular rank check is a diagnostic for the uniform rank proof in Lean.
"""

import argparse
import re
from pathlib import Path

from probe_cubic_parent_mca import checked_ranks
from probe_positive_jet_covers import evaluate, N, BUDGET
from probe_positive_jet_mca import charges
from probe_shaped_cubic_mca import checked_profiles

# Agreement, incidence cut, height, ungraded dimension, graded surplus, scalar charge.
PROFILES = [
    (
        739064229,
        547008121,
        1080,
        81097483838556,
        157107855,
        153987025892453957922230104079771066640,
    ),
    (
        497041839,
        281346203,
        1468,
        99428652053261,
        167214985,
        154022623002575354976256014503147314186,
    ),
    (
        334308381,
        146215636,
        1938,
        119139901506036,
        1111491017,
        154031330318233668760407853610130943603,
    ),
    (
        225561402,
        77288845,
        2312,
        143447112529905,
        965029988,
        154040636810215222979370789584582677098,
    ),
]


def price(k, A, L, H, caps):
    cubic, quadratic = [], []
    low = charges(k, A, H, L)[2]
    total = H + low * sum(t * t for t in range(caps[0] + 1))
    for z, cap in enumerate(caps[:-1]):
        t = cap - z
        width = 1 + 2 * k * (t - 1)
        assert H >= z and t > 0
        c3, c2, _ = charges(k, A, H - z, L)
        total += c3 * width**3 + c2 * t * width**2
        cubic.append(c3)
        quadratic.append(c2)
    return total, cubic, quadratic, low


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument(
        "--all-ranks",
        action="store_true",
        help="also check block ranks modulo 2^61 - 1 (requires python-flint)",
    )
    args = parser.parse_args()
    src = (
        Path(__file__).resolve().parents[2]
        / "ArkLib/Research/ProximityGap/Frontier/ShiftedCubicMca.lean"
    )
    text = src.read_text()
    params = re.findall(r"^\s*\|\s*(\d+)\s*=>\s*⟨([\d,\s]+)⟩", text, re.MULTILINE)
    prices = re.findall(r"^\s*\|\s*(\d+), z =>\s*\[([\d,\s]+)\]\.getD z 0", text, re.MULTILINE)
    assert len(prices) == 8 and len(params) == len(PROFILES) == 4
    saved = [N - row[0] for row in PROFILES]
    assert "def safe : Fin 4 → ℕ := !" + str(saved).replace(" ", "") in text
    scalar = re.search(r"def charge : Fin 4 → ℕ :=\s*!\[([\d,\s]+)\]", text)
    assert scalar and list(map(int, scalar.group(1).split(","))) == [row[-1] for row in PROFILES]
    for i, d in enumerate(checked_profiles()):
        A, L, H, dim, surplus, bill = PROFILES[i]
        rate, m, w, fs, caps = (d[key] for key in ["rate", "m", "W", "fs", "cs"])
        k = N // rate
        assert k <= L < A < d["A"]
        ranks, _, _ = checked_ranks(d, args.all_ranks)
        counts = evaluate(rate, A, m, w, L, fs, caps, ranks)
        assert counts[:4] == (H, dim, d["rank"], surplus)
        total, c3, c2, low = price(k, A, L, H, caps)
        assert total == bill <= BUDGET < counts[-1]
        fields = [A, k, m, w, caps[0], H, L, d["rank"], dim, c3[0], c2[0], low]
        branch, vals = params[i]
        assert int(branch) == i and list(map(int, vals.split(","))) == fields
        for ix, vector in ((i, c3), (i + 4, c2)):
            branch, vals = prices[ix]
            assert int(branch) == i and list(map(int, vals.split(","))) == vector
        at_next = evaluate(rate, A - 1, m, w, L, fs, caps, ranks)
        next_bill = price(k, A - 1, L, at_next[0], caps)[0]
        assert next_bill > BUDGET
        print(
            f"1/{rate} safe={N - A} gain={d['A'] - A} scalar_height={H} surplus={surplus} slack={BUDGET - bill}",
            flush=True,
        )
        print(
            f"  excess at constant height={counts[-1] - BUDGET} excess at next error={next_bill - BUDGET}",
            flush=True,
        )
    print("PASS. All graded counts, height prices, ablations and neighboring tests agree.")


if __name__ == "__main__":
    main()
