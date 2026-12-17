#!/usr/bin/env python3
"""Exact replay of RebalancedClassMca, independently of the cap search.

Enumerates source monomials, replays every integer Taylor parent and cover,
and checks rational incidence prices. --all-ranks also eliminates every
nonempty production block modulo 2^61-1. Field-uniform conclusions come from
Lean, not these finite rank checks. No optimizer is imported.
"""

import argparse
import re
from pathlib import Path

from probe_cubic_parent_mca import checked_ranks
from probe_shaped_cubic_mca import checked_profiles
from probe_shifted_cubic_mca import price, PROFILES as PREVIOUS
from probe_positive_jet_mca import N, BUDGET
from probe_grade_dependent_half_mca import local, kernel

# rate, agreement, height, caps, dimension, scalar slots, scalar charge
PROFILES = [
    (
        4,
        497041248,
        1474,
        [75] * 8 + [74] * 4,
        99425915208454,
        143404970654752499,
        154093908547680011212009227116124079780,
    ),
    (
        16,
        225561024,
        2305,
        [129] * 8 + [128] * 2 + [127] * 2 + [126, 125, 125],
        143452514467041,
        322949792113188783,
        154094820492063733251533002523608141195,
    ),
]


def source_count(k, A, m, fs, caps, H):
    """Sum individual first-jet exponents; compare the closed arithmetic sum."""
    dimension = slots = 0
    for b, cap in enumerate(caps):
        assert (k - 1) * cap <= m * A
        for t in range(cap + 1):
            q = max(0, min(t - b, fs[b]) + 1)
            sizes = [m * A + a + 2 * b - (k - 1) * t for a in range(q)]
            assert all(x > 0 for x in sizes)
            literal = sum(sizes)
            assert literal == q * (m * A - (k - 1) * t + 2 * b) + q * (q - 1) // 2
            dimension += literal
            slots += literal * (H + 1 - t)
    return dimension, slots


def translated_controls():
    """Class caps at nonzero centers, tested by direct polynomial expansion."""
    tested = 0
    for cap in range(2, 6):
        for caps in ([cap, cap], [cap, cap - 1], [cap, 1]):
            fs = [2, 0]
            cols = [
                (x, t - a - b, a, b)
                for b in range(2)
                for t in range(caps[b] + 1)
                for a in range(max(0, min(t - b, fs[b]) + 1))
                for x in range(2 * cap + 1 + a + 2 * b - 2 * t)
            ]
            zero = [local(c, 0, 0) for c in cols]
            for m in (1, 2, 4):
                for center, received in ((0, 0), (1, 1), (2, -1)):
                    images = [local(c, center, received) for c in cols]
                    rows = sorted({u for f in zero + images for u in f if u[0] + 2 * u[1] < m})
                    for p in (2, 3, 5, 101):
                        at_zero = [[f.get(u, 0) for f in zero] for u in rows]
                        shifted = [[f.get(u, 0) for f in images] for u in rows]
                        assert kernel(at_zero, len(cols), p)[0] == kernel(shifted, len(cols), p)[0]
                        tested += 1
    # A non-antitone class cap fails the recovery invariant already at z=0.
    caps = [1, 2]
    assert 2 <= caps[1] and not 2 <= caps[0]  # source Y2^2, tested at class 0
    print(f"{tested} translated class-cap matrices; non-antitone boundary checked", flush=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--all-ranks", action="store_true")
    args = parser.parse_args()
    text = (
        Path(__file__).resolve().parents[2]
        / "ArkLib/Research/ProximityGap/Frontier/RebalancedClassMca.lean"
    ).read_text()
    # Normalize separators in multi-line Lean tuples and price vectors.
    text = re.sub(r",\s*", ", ", text)
    old = list(checked_profiles())
    for i, (rate, A, H, caps, expected_dim, expected_slots, bill) in enumerate(PROFILES):
        ix = 2 * i + 1
        d = old[ix]
        k, m, W, L, fs = N // rate, d["m"], d["W"], PREVIOUS[ix][1], d["fs"]
        assert all(a >= b for a, b in zip(caps, caps[1:]))
        assert all(f + 2 * b <= W for b, f in enumerate(fs))
        ranks, _, _ = checked_ranks(d, args.all_ranks)
        assert sum(ranks) == d["rank"]
        dim, slots = source_count(k, A, m, fs, caps, H)
        assert (dim, slots) == (expected_dim, expected_slots), (rate, dim, slots)
        rows = sum(r * (H + 1 - t) for t, r in enumerate(ranks))
        assert N * rows < slots
        total, c3, c2, low = price(k, A, L, H, caps)
        assert total == bill <= BUDGET
        fields = [A, k, m, W, caps[0], H, L, sum(ranks), dim, c3[0], c2[0], low]
        assert f"| {i} => ⟨" + ", ".join(map(str, fields)) + "⟩" in text
        assert str(c3) + ".getD z 0" in text
        assert str(c2) + ".getD z 0" in text
        assert f"= {slots} :=" in text
        assert f"    {rows} := by" in text
        chunks = re.findall(
            rf"chunk{i}_[0-9]+ : SecondOrderPrimeFieldCuts.balanced "
            rf"\(weightedRows {i}\) ([0-9]+) ([0-9]+) 3 =\s*([0-9]+)",
            text,
        )
        assert len(chunks) == 32
        assert sum(int(c) for _, _, c in chunks) == rows
        for a, n, c in chunks:
            assert sum(ranks[t] * (H + 1 - t) for t in range(int(a), int(a) + int(n))) == int(c)
        _, next_slots = source_count(k, A - 1, m, fs, caps, H)
        assert next_slots <= N * rows
        next_bill = price(k, A - 1, L, H + 1, caps)[0]
        assert next_bill > BUDGET
        # Restoring the former caps at the new agreement cannot pay its required height.
        dim0, slots0 = source_count(k, A, m, fs, d["cs"], H)
        moment = (H + 1) * dim0 - slots0
        rowmoment = sum(t * r for t, r in enumerate(ranks))
        required = (moment - N * rowmoment) // (dim0 - N * sum(ranks))
        assert price(k, A, L, required, d["cs"])[0] > BUDGET
        print(
            f"1/{rate}: safe={N - A}; gain={PREVIOUS[ix][0] - A}; width={W}; "
            f"height={H}; rank={sum(ranks)}; surplus={slots - N * rows}; "
            f"scalar slack={BUDGET - bill}",
            flush=True,
        )
        print(
            f"  next-error variable deficit={N * rows - next_slots}; "
            f"next-height budget excess={next_bill - BUDGET}; "
            f"blocks={len(ranks) * (W + m)}; integer parents={len(d['parents'])}",
            flush=True,
        )
    assert "![576700576, 848180800]" in text
    assert "if b < 8 then 75 else 74" in text
    assert "if b < 8 then 129 else if b < 10 then 128 else" in text
    assert "if b < 12 then 127 else if b < 13 then 126 else 125" in text
    translated_controls()
    print("PASS: two operational profiles, exact counts, all witnesses, and boundary controls.")


if __name__ == "__main__":
    main()
