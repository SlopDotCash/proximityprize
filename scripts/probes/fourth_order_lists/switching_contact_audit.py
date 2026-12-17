"""Check a fresh switching_contact report against the Lean tables.

The full replay supplies the cone counts and local states. This separately
checks transcription, costs, the switch trajectory and the grade projection.
"""

import argparse
import json
import re
from fractions import Fraction
from pathlib import Path

from .switching_contact import HITS, N, D, REGULAR, require


def rational(obj):
    if type(obj) is int:
        return Fraction(obj)
    return Fraction(obj["numerator"], obj["denominator"])


def switch_check(report):
    """Reconstruct the descent inequalities without the schedule builder."""
    from . import fibre_low_weight as low

    sp = low.SOURCEM
    Z, S, J, K, ell = low.cd.source(sp, HITS)
    L = low.cd.mass(sp, 23, 9, 1, 81)
    gamma = HITS - D + 4
    rows = report["rows"]
    choices = report["choices"]
    require(len(rows) == 5 and choices == [0, 1, 1, 1], "switch coverage")
    require(rows[0][0] == 0 and rows[-1][1] == 0, "initial and final steps")
    require(0 < rows[0][1] < gamma and S > (gamma - rows[0][1]) * L, "initial surplus")
    for i, choice in enumerate(choices):
        last = rows[i][1]
        step, end, gap, floor = rows[i + 1]
        B, Q = map(rational, report["curves"][choice])
        v = Fraction(step, 10**7)
        require(0 < v <= Fraction(1, 144) and 0 <= end < last, "strict descent")
        require((B - N * Q * v - last) // 1 == gap > 0, "variance forcing")
        T = S + (N * ell * v // 1 - HITS) * Z - N * (J * ell**2 * v / 2 + K * ell * Fraction(1, 12))
        require((T - (gamma - end) * L) // (sp[0] * Z) == floor > 0, "strict interpolation")


def verify(output):
    path = Path(__file__).resolve().parents[3] / "ArkLib/Research/ProximityGap/Frontier"
    lean = (path / "SwitchingContact.lean").read_text()
    checks = output["checks"]
    summary = output["summary"]
    require(summary["agreements"] == HITS and summary["first_failure_at_least"] == N - HITS + 1,
            "production marking")
    bounds = output["bounds"]
    require(len({tuple(r[:3]) for r in bounds}) == len(bounds) == 268, "unique triples")
    require(max(r[3] for r in bounds) == summary["largest_bound"] < REGULAR, "maximum charge")
    tail = set(map(tuple, checks["initial"]["remaining"]))
    require(max(r[3] for r in bounds if tuple(r[:3]) in tail) == summary["largest_tail_bound"],
            "tail maximum")

    def table(name, values):
        match = re.search(rf"def {name} : Fin {len(values)} → ℕ :=\s*!\[([^\]]+)\]", lean)
        require(match and list(map(int, match[1].split(","))) == values, ("Lean table", name))

    for k, key, d, j, h in [(31, "reserved", 22, 13, D), (32, "top", 23, 15, 0)]:
        r = checks["low"][key]
        require(r["degree"] == d and len(r["loss"]) == k, "coefficient range")
        table(f"loss{d}", r["loss"])
        price = r["Y"] - r["board"][-1] * (r["Z"] - r["Y"])
        require(min(r["loss"][:j + 1]) >= price == r["X"] > 0, "low contact debit")
        require(r["raw"] + price * (N - h) == r["surplus"] > 0, "paid deficit")
        require(f"{-r['raw']} + {r['surplus']} ≤" in lean and f"{price} * e" in lean,
                "Lean coefficient correction")

    rows = [r for r in checks["26"]["rows"] if r["grade"] == 34]
    require([r["q"] for r in rows] == [1, 2], "both last degrees")
    gap = 19 * HITS - 25 * D + 7
    for r, name in zip(rows, ("linear", "quadratic"), strict=True):
        costs = r["debits"]
        losses = [max(costs) - c for c in costs]
        require(len(losses) == 38 and all(v % N == 0 for v in losses), "all contacts")
        loss = [v // N for v in losses]
        table(name, loss[:20])
        price = loss[19]
        require(0 < price <= r["excess_coefficient"] and loss[20] == 0, "price box")
        require(all(v >= (20 - i) * price for i, v in enumerate(loss)), "support line")
        require(r["original_surplus"] + gap * price == r["surplus"] > 0, "marked gain")
        require(f"{-r['original_surplus']} : ℕ) < {price} * {gap}" in lean, "Lean price")

    row = checks["initial"]["boundary"][1]["grade"]
    old = row["predecessor"]
    for offset, S, mass, margin in [(0, row["surplus"], row["mass"], 19),
                                    (1, old[4], old[5], -83)]:
        A = HITS - offset
        gamma = A - D + 4
        require(29 * D <= 84 * gamma, "height slope")
        require(S == row["support"][0] * A * row["Z"] - D * row["P"] + row["U"] - N * row["rank"],
                "source identity")
        require((S - 1) // mass + 1 - gamma == margin, "primary crossing")
        require(str(S) in lean and str(mass) in lean, "Lean primary constants")

    # The two maxima can be attained on distinct monomials. Enumerate the
    # union of all pairs of possible witnesses for the lower and upper tests.
    monomials = [(t + x, 3 * t + 2 * x) for t in range(26) for x in range(min(11, t) + 1)]
    pairs = {(max(a, b, 25), max(u, v, 75)) for a, u in monomials for b, v in monomials}
    for q in (1, 2):
        actual = {(r["grade"], m) for r in checks["25"]["rows"]
                  if r["q"] == q for m in r["weighted_grades"]}
        require(pairs <= actual, "all mixed grades")
    switch_check(checks["low"]["switch"])
    print("VERIFIED 103 Lean loss values, both primary margins, 268 bills,",
          len(pairs), "grade pairs per last degree and all five switching sections")


def main():
    parser = argparse.ArgumentParser(description=__doc__, allow_abbrev=False)
    parser.add_argument("report", type=Path)
    verify(json.loads(parser.parse_args().report.read_text()))


if __name__ == "__main__":
    main()
