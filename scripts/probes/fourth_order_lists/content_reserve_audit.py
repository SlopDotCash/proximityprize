"""Read the full content-reserve replay and independently price the new branches."""

import argparse
import json
from fractions import Fraction as F
from itertools import groupby
from math import gcd
from pathlib import Path

from . import graded_moments as gm
from . import switching_contact as sc
from . import switching_contact_audit as reference

A = 722281590
N = 2**30
D = 2**29 - 1
M = 10**9


def require(ok, *why):
    if not ok:
        raise ValueError(why)


def packets(d):
    # Distinct irreducible slopes indexed by packet size and numerator.
    pats = [(j, k - j) for k in range(2, d + 1) for j in range(1, k) if gcd(j, k) == 1]

    def choose(index, left, current):
        yield current
        for ix in range(index, len(pats)):
            x, y = pats[ix]
            if x + y > left:
                return
            yield from choose(ix, left - x - y, current + ((x, y),))

    yield from choose(0, d, ())


def rows(d, band):
    # Expand each packet into individual fractional roots. For the
    # discriminant compute directly from the sorted valuations.
    for entries in packets(d):
        fr = sorted([F(u, u + v) for u, v in entries for _ in range(u + v)])
        start = sum(fr, F(0))
        require(start.denominator == 1, "clipped degree")
        offset = int(start)
        faces = [(0, len(fr) - offset)]
        for val, cluster in groupby(fr):
            length = len(list(cluster))
            a = length * val
            b = length - a
            require(a.denominator == b.denominator == 1, "integral displacement")
            faces.append((faces[-1][0] + int(a), faces[-1][1] - int(b)))
        # Weight along the Newton diagram for a unit-multiplicity group.
        for ones in range(d - len(fr) + 1):
            x = ones + offset
            vals = fr + [F(1)] * ones
            C = sum(2 * t * (len(vals) - j - 1) for j, t in enumerate(vals))
            require(C.denominator == 1, "discriminant")
            # Loss is zero thereafter. Larger h only adds h to the ceiling.
            for h in range(len(band) + 1):
                L = max((band[h + i] if h + i < len(band) else 0) - j for i, j in faces)
                yield x + h + len(band) - L, h, int(C)


def local16():
    recs = set(rows(16, (9, 5, 3, 2, 2, 1, 1, 1, 1)))
    require(max(g for g, h, _ in recs if not h) == 16, "h=0 bound")
    answers = []
    for Y, z, F0 in [
        (
            6844187247427456981374,
            4408670719325060006718,
            92594486500733129549363515415626,
        ),
        (
            6844175694036515160561,
            4408662961930557863379,
            92594028017502744877279075622367,
        ),
    ]:
        v = 32207204
        require(30 * v <= M and 0 < z <= Y, "height and monotonicity")

        def price(w, z=z, Y=Y, v=v):
            return max(
                -((-g * M * z) // Y) - h * M - c * v for g, h, c in recs if h <= w
            )

        b, b0 = price(9), price(0)
        raw = M * F0 - Y * (v * 240 * D + M * D + N * b)
        gain = (N - D - 2 * D // 3) * (b - b0) * Y
        require(raw < 0 < raw + gain, "corrected direct comparison")
        answers.append((b, b0, raw // (M * Y), (raw + gain) // (M * Y)))
    print("independent simple16", len(recs), answers, flush=True)
    return answers


def local19():
    recs = set(rows(19, (6, 3, 2, 2, 1, 1)))
    c, s, Q, v = 8335538506, -20166666667, 29000000000, 27777773
    require(36 * v <= M, "degree 19 height")
    minimum = None
    for g, h, C in recs:
        b = s - M * g
        x = max(0, min(1, F(-b, 2 * Q)))
        slack = c + h * M + v * C + b * x + Q * x * x
        require(slack >= 0, "pointwise quadratic", g, h, C)
        minimum = slack if minimum is None else min(minimum, slack)
    B = 24 * D + A - 6 - (N * c + s * A + F(Q * A * A, N) + 19 * 18 * D * v) / M
    print(
        "independent simple19",
        len(recs),
        "least slack",
        minimum,
        "intercept",
        B,
        flush=True,
    )
    return B


def f(x):
    if isinstance(x, dict):
        return F(x["numerator"], x["denominator"])
    return F(x)


def section19(r):
    Z, S, J, K, ell = map(f, r["source"])
    b = local19()
    require(b == f(r["B"]) and f(r["q"]) == 29, "intercept")
    gamma = A - D + 4
    L = r["L"]
    m = 320000
    rows = r["rows"]
    require(len(rows) == 24 and rows[0][0] == rows[-1][1] == 0, "coverage 19")
    u = rows[0][1]
    require(u < gamma and S > (gamma - u) * L, "initial 19")
    for step, end, gap, floor in rows[1:]:
        v = F(step, 10**7)
        require(
            0 < v <= F(1, 144) and end < u and (b - 29 * N * v - u) // 1 == gap > 0,
            "variance 19",
        )
        delta = (
            S
            + (N * ell * v // 1 - A) * Z
            - N * (J * ell * ell * v / 2 + K * ell / 12)
            - (gamma - end) * L
        )
        require(delta // (m * Z) == floor > 0, "descent 19")
        u = end
    print("verified simple19 stages", len(rows), min(row[3] for row in rows))


def section16(r):
    answers = local16()
    for i, v in enumerate(r["signed"]["rows"]):
        q = v["q"]
        require(
            q == i + 1 and (v["b"], v["b0"], v["old_floor"], v["floor"]) == answers[i],
            "prices",
        )
        F0 = (
            100000 * A * (v["Z"] - v["Y"])
            - D * (v["T"] - v["P"])
            + v["U"]
            - v["Q"]
            + (26 * D - 12) * v["Y"]
            - N * (v["R"] - v["rr"])
        )
        require(F0 == v["F0"], "source check")
    # Enumerate partitions by a generating function for each multiplicity.
    cnt = [1] + [0] * 26
    for u in range(1, 27):
        cnt = [
            x + sum(cnt[i - u * j] for j in range(2, 1 + i // u))
            for i, x in enumerate(cnt)
        ]
    fresh = sum(
        cnt[d - r] for r in range(4, 13) for d in range(r, 27) if 3 * d + 2 * r == 93
    )
    total = sum(
        cnt[d - r] for r in range(4, 13) for d in range(r, 27) if 3 * d + 2 * r <= 93
    )
    require(
        fresh == 40 and total == 1985 and total == r["patterns"] + 1, "new patterns"
    )
    require(
        r["sections"] == 2
        and r["least_moment_floor"] > 0
        and r["grade"]["grade"] == 94,
        "moment",
    )
    print("verified new patterns", fresh, "total", total, "states", r["states"])


def primary(row, a, b, excess):
    m = row["support"][0]
    gamma = A - D + 4
    require(a * D <= b * (gamma + excess), "slope")
    S = m * A * row["Z"] - D * row["P"] + row["U"] - N * row["rank"]
    require(
        S == row["surplus"] and 0 < row["margin"] == (S - 1) // row["mass"] + 1 - gamma,
        "primary",
    )
    require(row["charge"] < sc.REGULAR, "charge")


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
    boundary = initial["boundary"][1]
    for row, a, b, e in [
        (initial["primary"][3], 10, 29, 0),
        (boundary["grade"], 1, 3, 0),
        (boundary["high"], 1, 1, 2 * D // 3),
    ]:
        primary(row, a, b, e)
    section16(boundary)
    low = checks["low"]
    section19(low["adjusted19"])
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
    for r in checks[25]["weighted"]["rows"]:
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
