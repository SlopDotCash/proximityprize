#!/usr/bin/env python3
"""Exact replay of the operational common-parent MCA profiles.

Standard library only. Lean proves the field-uniform support, normalized
matrix transfer, primitive interpolation and operational bounds separately.
This replay checks integer polynomial containment, primal/dual support
witnesses, all scalar budgets, and fixed-profile adjacent failures.
"""

from itertools import product
from pathlib import Path
import re
from probe_positive_jet_covers import evaluate, high_count, N, BUDGET
from probe_positive_jet_matching import maximum_matching, verify, coefficient, small_checks
from probe_quadratic_taylor_parent import (
    source,
    residuals,
    multiply,
    power,
    substitute,
    Q,
    modular_rank,
    boundaries,
)

PROFILES = [
    {
        "rate": 2,
        "A": 739118308,
        "m": 44,
        "W": 18,
        "L": 547048257,
        "fs": [18, 16, 14, 12, 10, 8, 6, 4, 2],
        "cs": [60, 60, 60, 60, 60, 60, 60, 60, 60],
        "H": 1138,
        "dim": 72510589723239,
        "rank": 67274,
        "C3": 21990,
        "C2": 72298641045378,
        "B": 28681411125386342102812,
        "surplus": 19560286,
        "charge": 154059268733136071795504020550351543330,
        "covers": [
            [44, 5, 1],
            [46, 4, 2],
            [47, 4, 1],
            [48, 3, 3],
            [49, 3, 2],
            [50, 2, 4],
            [50, 3, 1],
            [51, 2, 3],
            [52, 1, 5],
            [52, 2, 2],
            [53, 1, 4],
            [53, 2, 1],
            [54, 0, 6],
            [54, 1, 3],
            [55, 0, 5],
            [55, 1, 2],
            [56, 0, 4],
            [56, 1, 1],
            [57, 0, 3],
            [58, 0, 2],
            [59, 0, 1],
        ],
        "parents": [
            [29, 15, 0, 1],
            [30, 14, 0, 2],
            [31, 13, 0, 3],
            [32, 12, 0, 4],
            [32, 13, 0, 1],
            [33, 11, 0, 5],
            [33, 12, 0, 2],
            [34, 10, 0, 6],
            [34, 11, 0, 3],
            [35, 10, 0, 4],
            [35, 11, 0, 1],
            [36, 9, 0, 5],
            [36, 10, 0, 2],
            [37, 9, 0, 3],
            [38, 8, 0, 4],
            [38, 9, 0, 1],
            [39, 8, 0, 2],
            [40, 7, 0, 3],
            [41, 7, 0, 1],
            [42, 6, 0, 2],
            [44, 5, 1, 1],
        ],
    },
    {
        "rate": 4,
        "A": 497077409,
        "m": 41,
        "W": 25,
        "L": 281424558,
        "fs": [25, 23, 21, 19, 17, 15, 13, 11, 9, 7, 5, 2],
        "cs": [75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75],
        "H": 1454,
        "dim": 98926792880811,
        "rank": 91533,
        "C3": 66271,
        "C2": 109781272300454,
        "B": 16295884802477808382881,
        "surplus": 288224263,
        "charge": 154014436698098077643560944823281059113,
        "covers": [
            [41, 7, 2],
            [42, 7, 1],
            [43, 6, 3],
            [44, 6, 2],
            [45, 5, 4],
            [45, 6, 1],
            [46, 5, 3],
            [47, 4, 5],
            [47, 5, 2],
            [48, 4, 4],
            [48, 5, 1],
            [49, 3, 6],
            [49, 4, 3],
            [50, 3, 5],
            [50, 4, 2],
            [51, 2, 7],
            [51, 3, 4],
            [51, 4, 1],
            [52, 2, 6],
            [52, 3, 3],
            [53, 1, 8],
            [53, 2, 5],
            [53, 3, 2],
            [54, 1, 7],
            [54, 2, 4],
            [54, 3, 1],
            [55, 1, 6],
            [55, 2, 3],
            [56, 0, 8],
            [56, 1, 5],
            [56, 2, 2],
            [57, 0, 7],
            [57, 1, 4],
            [57, 2, 1],
            [58, 0, 6],
            [58, 1, 3],
            [59, 0, 5],
            [59, 1, 2],
            [60, 0, 4],
            [60, 1, 1],
            [61, 0, 3],
            [62, 0, 2],
            [63, 0, 1],
        ],
        "parents": [
            [19, 22, 0, 1],
            [20, 21, 0, 2],
            [21, 20, 0, 3],
            [22, 19, 0, 4],
            [22, 20, 0, 1],
            [23, 18, 0, 5],
            [23, 19, 0, 2],
            [24, 17, 0, 6],
            [24, 18, 0, 3],
            [25, 16, 0, 7],
            [25, 17, 0, 4],
            [25, 18, 0, 1],
            [26, 16, 0, 5],
            [26, 17, 0, 2],
            [27, 15, 0, 6],
            [27, 16, 0, 3],
            [28, 14, 0, 7],
            [28, 15, 0, 4],
            [28, 16, 0, 1],
            [29, 13, 0, 8],
            [29, 14, 0, 5],
            [29, 15, 0, 2],
            [30, 13, 0, 6],
            [30, 14, 0, 3],
            [31, 12, 0, 7],
            [31, 13, 0, 4],
            [31, 14, 0, 1],
            [32, 12, 0, 5],
            [32, 13, 0, 2],
            [33, 11, 0, 6],
            [33, 12, 0, 3],
            [34, 11, 0, 4],
            [34, 12, 0, 1],
            [35, 10, 0, 5],
            [35, 11, 0, 2],
            [36, 10, 0, 3],
            [37, 9, 0, 4],
            [37, 10, 0, 1],
            [38, 9, 0, 2],
            [39, 8, 1, 3],
            [40, 8, 0, 1],
            [41, 7, 2, 2],
            [43, 6, 3, 1],
        ],
    },
    {
        "rate": 8,
        "A": 334400770,
        "m": 40,
        "W": 33,
        "L": 146250208,
        "fs": [31, 29, 27, 25, 23, 21, 18, 16, 14, 11, 9, 6, 4],
        "cs": [98, 98, 98, 98, 98, 98, 98, 98, 98, 97, 97, 97, 97],
        "H": 1936,
        "dim": 120314295381755,
        "rank": 111067,
        "C3": 210219,
        "C2": 174945136463195,
        "B": 9702028721652065898399,
        "surplus": 788198142,
        "charge": 154057817896823823579523175472616069600,
        "covers": [
            [44, 10, 1],
            [46, 9, 2],
            [47, 9, 1],
            [48, 8, 3],
            [49, 8, 2],
            [50, 8, 1],
            [51, 7, 3],
            [52, 7, 2],
            [53, 6, 4],
            [53, 7, 1],
            [54, 6, 3],
            [55, 6, 2],
            [56, 5, 4],
            [56, 6, 1],
            [57, 5, 3],
            [58, 5, 2],
            [59, 4, 4],
            [59, 5, 1],
            [60, 4, 3],
            [61, 4, 2],
            [62, 3, 4],
            [62, 4, 1],
            [63, 3, 3],
            [64, 3, 2],
            [65, 3, 1],
            [66, 2, 3],
            [67, 2, 2],
            [68, 2, 1],
        ],
        "parents": [
            [25, 22, 0, 1],
            [26, 21, 0, 2],
            [27, 20, 0, 3],
            [28, 19, 0, 4],
            [29, 18, 0, 5],
            [30, 18, 0, 1],
            [31, 17, 0, 2],
            [32, 16, 0, 3],
            [33, 16, 0, 1],
            [34, 15, 0, 2],
            [36, 14, 0, 1],
        ],
    },
    {
        "rate": 16,
        "A": 225774454,
        "m": 39,
        "W": 39,
        "L": 77401883,
        "fs": [37, 36, 34, 32, 30, 27, 25, 23, 20, 18, 15, 12, 10, 7, 4],
        "cs": [129, 129, 129, 129, 129, 129, 129, 129, 128, 128, 128, 127, 127, 127, 127],
        "H": 2293,
        "dim": 149374049997447,
        "rank": 137477,
        "C3": 619776,
        "C2": 259084148838523,
        "B": 5292512366349400163686,
        "surplus": 339647741,
        "charge": 154046175568905969896855356767361889929,
        "covers": [
            [14, 37, 1],
            [15, 36, 1],
            [16, 35, 1],
            [17, 33, 2],
            [17, 34, 1],
            [18, 32, 2],
            [18, 33, 1],
            [19, 31, 2],
            [19, 32, 1],
            [20, 30, 2],
            [20, 31, 1],
            [21, 29, 2],
            [21, 30, 1],
            [22, 28, 2],
            [22, 29, 1],
            [23, 27, 2],
            [23, 28, 1],
            [24, 26, 2],
            [24, 27, 1],
            [25, 25, 2],
            [25, 26, 1],
            [26, 24, 2],
            [26, 25, 1],
            [27, 23, 2],
            [27, 24, 1],
            [28, 22, 2],
            [28, 23, 1],
            [29, 21, 2],
            [29, 22, 1],
            [30, 20, 2],
            [30, 21, 1],
            [31, 19, 2],
            [31, 20, 1],
            [32, 19, 1],
            [33, 18, 1],
            [34, 17, 1],
            [35, 16, 1],
            [43, 12, 1],
            [45, 11, 1],
            [46, 11, 1],
            [47, 10, 1],
            [48, 10, 1],
            [49, 10, 1],
            [50, 9, 1],
            [51, 9, 1],
            [52, 8, 2],
            [52, 9, 1],
            [53, 8, 1],
            [54, 8, 1],
            [55, 7, 2],
            [55, 8, 1],
            [56, 7, 1],
            [57, 6, 3],
            [57, 7, 1],
            [58, 6, 2],
            [58, 7, 1],
            [59, 6, 1],
            [60, 5, 3],
            [60, 6, 1],
            [61, 5, 2],
            [61, 6, 1],
            [62, 5, 1],
            [63, 4, 3],
            [63, 5, 1],
            [64, 4, 2],
            [64, 5, 1],
            [65, 4, 1],
            [66, 3, 3],
            [66, 4, 1],
            [67, 3, 2],
            [67, 4, 1],
            [68, 3, 1],
            [69, 2, 3],
            [69, 3, 1],
            [70, 2, 2],
            [70, 3, 1],
            [71, 2, 1],
            [72, 2, 1],
            [73, 1, 2],
            [73, 2, 1],
            [74, 1, 1],
            [75, 1, 1],
            [76, 1, 1],
        ],
        "parents": [],
    },
]


def literal_residuals(t, lo, w, fs, i, j):
    return {
        (t - i - 2 * j - a - b, a, b)
        for a in range(w + 1)
        for b in range(len(fs))
        if a + b + i + 2 * j <= t
        and b + i + j < len(fs)
        and lo <= a + 2 * b + 2 * i + j
        and a + 2 * b + 2 * i + 2 * j <= w
        and all(a + 2 * (j - s) <= fs[b + i + s] for s in range(j + 1))
    }


def check_source_text():
    path = (
        Path(__file__).resolve().parents[2]
        / "ArkLib/Research/ProximityGap/Frontier/TaylorParentMca.lean"
    )
    text = path.read_text()
    # Compare all profile fields, allowing the Lean declaration to wrap after any comma.
    rows = re.findall(r"^\s*\|\s*(\d+)\s*=>\s*⟨([\d,\s]+)⟩", text, re.MULTILINE)
    assert len(rows) == len(PROFILES)
    for idx, d in enumerate(PROFILES):
        fields = [
            d["A"],
            N // d["rate"],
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
        branch, values = rows[idx]
        assert int(branch) == idx and list(map(int, values.split(","))) == fields
        assert str(d["fs"]).replace(" ", "") + ".getD b 0" in text
        for t, z, b in d["covers"]:
            assert f"| {idx}, {t}, {z} => {b}\n" in text
        for t, z, i, j in d["parents"]:
            assert f"| {idx}, {t}, {z} => some ({i},{j})" in text


def profile(d, oldsafe):
    rate, A, m, w, L, fs, cs = (d[k] for k in ["rate", "A", "m", "W", "L", "fs", "cs"])
    cuts = {(t, z): b for t, z, b in d["covers"]}
    parents = {(t, z): (i, j) for t, z, i, j in d["parents"]}
    ranks, covers = [], []
    strict = None
    for t in range(cs[0] + 1):
        total = previous = 0
        for z in range(w + m):
            lo, outlo, hi = max(w - z, 0), max(w - z - t, 0), max(w + m - z - t, 0)
            cols = sorted(source(t, lo, w, fs))
            rows = [
                (b, e) for e in range(t + 1) for b in range(t - e + 1) if outlo <= b + 2 * e < hi
            ]
            cut = cuts.get((t, z), 0 if len(rows) <= len(cols) else t + 1)
            rcover = {r for r, (b, e) in enumerate(rows) if b >= cut}
            ccover = {c for c, (_, a, b) in enumerate(cols) if b < cut}
            cover = len(rcover) + len(ccover)
            assert len(rcover) == high_count(t, outlo, hi, 0, cut)
            edges = [
                [r for r, (v, e) in enumerate(rows) if v >= b and t - v - e >= a]
                for _, a, b in cols
            ]
            assert all(c in ccover or r in rcover for c, ee in enumerate(edges) for r in ee)
            matching = verify(edges, len(rows), *maximum_matching(edges, len(rows)))
            assert matching == cover
            bound = cover
            if (t, z) in parents:
                i, j = parents[t, z]
                u = literal_residuals(t, lo, w, fs, i, j)
                assert u == residuals(t, lo, w, fs, i, j)
                parent = multiply({(0, 0, i): 1}, power(Q, j))
                assert all(
                    a + b + c == i + 2 * j
                    and i <= c <= i + j
                    and 2 * i + j <= b + 2 * c <= 2 * i + 2 * j
                    for a, b, c in parent
                )
                assert all(set(multiply(parent, {e: 1})) <= set(cols) for e in u)
                assert all(b + 2 * e >= i + 2 * j for _, b, e in substitute(parent))
                n = t - i - 2 * j
                residual_outputs = sum(
                    b + 2 * e < hi - i - 2 * j
                    for e in range(max(0, n + 1))
                    for b in range(n - e + 1)
                )
                bound = len(cols) - len(u) + residual_outputs
                assert bound < cover
                if strict is None or cover - bound > strict[0]:
                    strict = (
                        cover - bound,
                        t,
                        z,
                        cols,
                        rows,
                        bound,
                        cover,
                        len(u),
                        residual_outputs,
                    )
            previous += cover
            total += bound
        ranks.append(total)
        covers.append(previous)
    expected = (d["H"], d["dim"], d["rank"], d["surplus"], d["charge"])
    result = evaluate(rate, A, m, w, L, fs, cs, ranks)
    assert result == expected and result[-1] <= BUDGET
    adjacent = evaluate(rate, A - 1, m, w, L, fs, cs, ranks)
    assert adjacent[-1] > BUDGET
    ablated = evaluate(rate, A, m, w, L, fs, cs, covers)
    if parents:
        assert ablated[-1] > BUDGET
    if strict:
        gain, t, z, cols, rows, bound, cover, u, r = strict
        matrix = [[coefficient(t, a, b, v, e) for _, a, b in cols] for v, e in rows]
        rk = modular_rank(matrix, 101)
        assert rk <= bound
        print(
            f"  strict block t,z={t, z}: columns={len(cols)} support_matching={cover} "
            f"parent_rank_upper={bound} residual_dimensions={u, r} F101_rank={rk}",
            flush=True,
        )
    print(
        f"rate=1/{rate} safe={N - A} floor={N - A + 1} gain={N - A - oldsafe} "
        f"blocks={(cs[0] + 1) * (w + m)} parent_blocks={len(parents)} "
        f"rank_saving={sum(covers) - sum(ranks)}",
        flush=True,
    )
    print(f"  H,dim,rank,surplus,charge={result}", flush=True)
    print(
        f"  A-1 charge={adjacent[-1]}; without_parent H={ablated[0]} charge={ablated[-1]}",
        flush=True,
    )


def main():
    check_source_text()
    boundaries()
    for t, w, lo, fs, i, j in product(
        range(5), range(5), range(6), [[], [0], [3, 1, 0], [0, 2]], range(3), range(3)
    ):
        assert literal_residuals(t, lo, w, fs, i, j) == residuals(t, lo, w, fs, i, j)
    small_checks()
    for d, old in zip(PROFILES, [334447656, 576430941, 739320306, 847967370]):
        profile(d, old)
    print(
        "PASS: all polynomial/support certificates, matching-cover witnesses, budgets and boundaries"
    )
    print(
        "LIMIT: BLS-budget production bounds; no exact thresholds, named-prime transfer, or optimality claim"
    )


if __name__ == "__main__":
    main()
