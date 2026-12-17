"""Read an exact replay and check changed inequalities, inventories and charges.

This is an independent arithmetic and coverage check. It shares the exact
monomial counting engine and trusts the source rank tables in the report.
"""

import argparse
import json
import re
from collections import Counter
from fractions import Fraction as F
from pathlib import Path

from . import content_reserve_audit as prior
from . import fibre_low_weight as fl
from . import graded_moments as gm
from . import switching_contact as sc
from . import switching_contact_audit as reference
from .content_reserve_audit import f, require

A = 722278000
D = 2**29 - 1
N = 2**30
M = 10**9
G = A - D + 4


def distribution(d, r0, r1):
    # Select zero copies or at least two copies of each multiplicity.
    p = [1] + [0] * d
    for k in range(1, d + 1):
        p = [
            x + sum(p[i - j * k] for j in range(2, i // k + 1)) for i, x in enumerate(p)
        ]
    by_grade = Counter()
    for r in range(r0, r1 + 1):
        for t in range(r, d + 1):
            by_grade[max(3 * d, 3 * t + 2 * r)] += p[t - r]
    return +by_grade


def boundary(rows):
    local = set(prior.rows(16, (9, 5, 3, 2, 2, 1, 1, 1, 1)))
    require(max(g for g, h, _ in local if h == 0) == 16, "contact cap")
    v = 32207204
    require(30 * v <= M, "height")
    for d, b in zip((25, 26, 27), rows, strict=True):
        cut = {25: 96, 26: 95, 27: 90}[d]
        require(b["d"] == d and b["grade"]["grade"] == cut, "degree and cut")
        prior.primary(b["grade"], 1, 3, 0)
        dist = distribution(d, 4, 12)
        n = sum(x for k, x in dist.items() if k < cut)
        require(n == b["patterns"] + (27 - d), "retained partitions")
        require(b["least_moment_floor"] > 0 and b["sections"] > 0, "moment gaps")
        E = {25: 900000000, 26: 2 * D // 3, 27: 0}[d]
        high = (
            [(93, 2, 1, E), (95, 5, 6, D // 2)]
            if d == 25
            else [(93, 1, 1, E)]
            if d == 26
            else []
        )
        for row, (grade, a, c, e) in zip(b["high"], high, strict=True):
            require(row["grade"] == grade, "high slope")
            prior.primary(row, a, c, e)
        for grade, rec in zip(range(93, cut), b["signed"], strict=True):
            for q, r in enumerate(rec["rows"], 1):
                require(q == r["q"], "signed q")
                Y, z = r["Y"], r["z"]
                require(0 < z <= Y, "quotient")

                def price(hmax, Y=Y, z=z):
                    return max(
                        -((-M * z * g) // Y) - M * h - v * C
                        for g, h, C in local
                        if h <= hmax
                    )

                p, p0 = price(9), price(0)
                require((p, p0) == (r["b"], r["b0"]), "content prices", d, q, grade)
                F0 = (
                    100000 * A * (r["Z"] - Y)
                    - D * (r["T"] - r["P"])
                    + r["U"]
                    - r["Q"]
                    + (d * D - 12) * Y
                    - N * (r["R"] - r["rr"])
                )
                cap = (d - 25) * D
                raw = M * F0 - Y * (240 * v * D + M * cap + N * p)
                require(
                    raw == r["raw"]
                    and raw + Y * (N - cap - E) * (p - p0) == r["raw"] + r["gain"] > 0,
                    "signed",
                )
        if d == 25:
            for q, r in enumerate(b["top"], 1):
                loss = max(r["costs"]) - max(r["costs"][:16])
                require(
                    r["sigma"] > 0
                    and r["rho"]
                    == 98 * (r["sigma"] + r["rho"] * r["z"]) // (100 * r["z"])
                    and q == r["q"],
                    "top price",
                )
                require(r["raw"] + (N - D // 2) * loss == r["margin"] > 0, "top bound")
            require(len(b["top"]) == 2, "top cover")
        print("weight twelve", d, n, b["sections"], b["least_moment_floor"])


def descent(src, rows, mass, m, curves=None):
    Z, S, J, K, ell = map(f, src)
    require(rows[0][0] == rows[-1][1] == 0, "range coverage")
    prev = rows[0][1]
    require(0 <= prev < G and S > (G - prev) * mass, "initial")
    for t, end, gap, floor in rows[1:]:
        v = F(t, 10**7)
        require(0 < v <= F(1, 144) and 0 <= end < prev and gap > 0, "variance")
        if curves:
            require(min(B - N * Q * v - prev for B, Q in curves) // 1 == gap, "gap")
        budget = (
            S + (N * ell * v // 1 - A) * Z - N * (J * ell**2 * v / 2 + K * ell / 12)
        )
        require((budget - (G - end) * mass) // (m * Z) == floor > 0, "section")
        prev = end


def graded_low(low):
    src = fl.cd.source(fl.SOURCE8, A)
    ranges = low["graded_ranges"]
    for d in (21, 22):
        # Degree 21 omits two direct profiles with 12 and 13 simple roots.
        # Degree 22 also omits 14 simple roots and 8 simple plus 3 double.
        counts = distribution(d, 3, 8)
        for deg in [20, 21] if d == 21 else [20, 21, 22, 22]:
            counts[max(3 * d, 3 * deg + 16)] -= 1
        entries = ranges[str(d)]
        require(
            [(g, k) for g, k, _, _ in entries] == sorted((+counts).items()),
            "grade cover",
        )
        for g, _, mass, seq in entries:
            require(mass == fl.cd.mass(fl.SOURCE8, d, 8, 1, g), "mass")
            descent(src, seq, mass, fl.SOURCE8[0])
        worst = max(len(s) for _, _, _, s in entries)
        require(worst == len(low["weight_eight_schedules"][str(d)]), "section budget")
        print("weight eight", d, sum(counts.values()), worst)
    r = ranges["19"]
    prior.A = A
    B = prior.local19()
    require(f(r["B"]) == B and f(r["Q"]) == 29, "quadratic")
    require(r["mass"] == fl.cd.mass(fl.SOURCEM, 25, 9, 1, 87), "nineteen")
    descent(r["source"], r["rows"], r["mass"], fl.SOURCEM[0], [(B, 29)])
    print("weight ten, nineteen simple roots", len(r["rows"]))


def affine25(r):
    p = r["priced"]
    lam = f(p["price"])
    Y, z = r["Y"], r["Z"] - r["Y"]
    W, V, c, b, rho, tilts = r["spec"]
    require(
        4 * c <= W <= V
        and len(tilts) == 1
        and tilts[0][:2] == [3, 2]
        and tilts[0][2] >= 3 * V,
        "source",
    )
    require(0 <= lam <= Y - rho * z and z > 0, "price feasibility")
    costs = r["costs"]
    require(len(costs) == 37, "contacts")
    M0 = max(costs)
    intercept = max(C - lam * g for g, C in enumerate(costs))
    B = 24 * D - 7 + A
    S = (
        (A * b - rho * B) * z
        - D * (r["T"] - r["Tprime"])
        + r["U"]
        - r["Uprime"]
        + (25 * D - 11) * Y
    )
    delta = S - ((N - A) * M0 + A * intercept + lam * B)
    require(delta == f(r["target_surplus"]) > 0, "marked debit")
    slope = (b - rho) * z + M0 - intercept - lam
    require(slope == f(p["slope"]) > 0, "slope")
    require(0 < delta - (A - p["endpoint"]) * slope <= slope, "endpoint")


def check_lean_rows(rows):
    """Compare all 46 moment summaries and 1,702 contact costs with Lean."""
    filename = (
        Path(__file__).resolve().parents[3]
        / "ArkLib/Research/ProximityGap/Frontier/ListMarkedPrices.lean"
    )
    data = filename.read_text().split("def prices : List Price := [", 1)[1]
    data = data.split("def price (i", 1)[0]
    entries = re.findall(r"⟨([^⟩]*)⟩", data)
    require(len(entries) == len(rows) == 46, "price table length")
    for i, (entry, r) in enumerate(zip(entries, rows, strict=True)):
        p = r["priced"]
        target = [
            1 + i // 23,
            75 + i % 23,
            *r["spec"][3:5],
            r["Z"],
            r["Y"],
            r["T"] - r["Tprime"],
            r["U"] - r["Uprime"],
            12 * f(p["price"]),
            12 * p["M"],
            12 * f(p["Mt"]),
            *r["costs"],
        ]
        require((r["q"], r["grades"]) == (target[0], [target[1]]), "grade index")
        require(
            [int(x) for x in re.findall(r"-?[0-9]+", entry)] == target,
            ("Lean inputs", i),
        )
    print("Lean tables match all 46 prices and 1702 contact costs")


def main():
    parser = argparse.ArgumentParser(description=__doc__, allow_abbrev=False)
    parser.add_argument("report", type=Path)
    args = parser.parse_args()
    require(__debug__, "inherited checks require assertions enabled")
    record = json.loads(args.report.read_text())
    require(record["summary"]["agreements"] == A, "agreement marking")
    checks = {p: record["checks"][str(p)] for p in sc.base.PIECES}
    checks["twelve"]["population_bounds"] = {
        int(d): x for d, x in checks["twelve"]["population_bounds"].items()
    }
    checks["initial"]["remaining"] = list(map(tuple, checks["initial"]["remaining"]))
    for d in (25, 26, 27, 28):
        for row in checks[d]["rows"]:
            row["surplus"] = f(row["surplus"])
    full = sc.base.combine(checks, A, N - A + 1)
    xs = full["bounds"]
    require(
        {tuple(row[:3]) for row in xs} == gm.TERMINAL and len(xs) == 268, "exact cover"
    )
    require(all(0 < row[3] < sc.REGULAR for row in xs), "all populations")
    initial = checks["initial"]
    prior.A = A
    primary = initial["primary"][3]
    prior.primary(primary["larger"], 1, 3, 0)
    require(
        [r["q"] for r in primary["affine31"]] == [1, 2]
        and all(r["margin"] > 0 for r in primary["affine31"]),
        "affine cover",
    )
    boundary(initial["boundary"])
    low = checks["low"]
    graded_low(low)
    reference.HITS = A
    reference.switch_check(low["switch"])
    require(
        len(low["moment_rows"]) == 1208
        and min(row[0] for row in low["moment_rows"]) > 0,
        "all moment rows",
    )
    for q, w, d, bill in low["charges"]:
        if w not in (9, 10) or d > (24 if w == 9 else 25):
            continue
        from . import fibre_low_weight as fl

        nr = fl.af.s.nr
        section = max(59 if w == 9 else 19, max(row[1] for row in low["moment_rows"]))
        small = (
            section
            * q
            * fl.ep.phi(d, w, max(nr.v, fl.SOURCEM[2]), max(nr.W, fl.SOURCEM[1]))
        )
        _, W, V, _, _ = fl.af.s.old.pr.L_ROW
        large = q * fl.ep.phi(d, w, V, W)
        from math import ceil

        require(
            bill == ceil(max(small, large) * (D + 81) ** 3) + 2 * d, "moment charge"
        )
    for d, j, h, k in [(22, 13, D, "reserved"), (23, 15, 0, "top")]:
        r = low[k]
        price = r["Y"] - r["board"][-1] * (r["Z"] - r["Y"])
        require(
            min(r["loss"][: j + 1]) >= price == r["X"] > 0
            and r["raw"] + price * (N - h) == r["surplus"] > 0,
            "coefficient",
        )
    gap = 19 * A - 25 * D + 7
    for row in checks[26]["rows"]:
        if row["grade"] != 34:
            continue
        costs = row["debits"]
        losses = [(max(costs) - v) // N for v in costs]
        l = losses[19]
        require(
            0 < l <= row["excess_coefficient"]
            and all(v >= (20 - i) * l for i, v in enumerate(losses)),
            "grade34 prices",
        )
        require(
            row["original_surplus"] + gap * l == row["surplus"] > 0, "grade34 margin"
        )
    pairs = [(t + x, 3 * t + 2 * x) for t in range(26) for x in range(min(t, 11) + 1)]
    actual = {(max(t, u, 25), max(v, w, 75)) for t, v in pairs for u, w in pairs}
    for q in (1, 2):
        cover = {
            (r["grade"], g)
            for r in checks[25]["rows"]
            if r["q"] == q
            for g in r["weighted_grades"]
        }
        require(actual <= cover, "grade25 coverage")
    check_lean_rows(checks[25]["weighted"]["rows"])
    for r in checks[25]["weighted"]["rows"]:
        affine25(r)
        value = f(r["priced"]["surplus"]) - (722298000 - A) * f(r["priced"]["slope"])
        require(value == f(r["target_surplus"]) > 0, "degree25 marking")
    require(
        record["summary"] == full["summary"] and record["bounds"] == full["bounds"],
        "transcribed charges",
    )
    print(
        "PASS component reassembly, all 268 cases and independent changed-price checks"
    )


if __name__ == "__main__":
    main()
