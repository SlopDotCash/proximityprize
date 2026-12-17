"""All six initial exclusions at 722283000 hits, with exact boundary repairs.

Uses standard-library, assertion-independent in-tree engines. This is a
standalone initial-region proof, not the complete 68-case production bound.
"""

import argparse
import json
from pathlib import Path
from contextlib import contextmanager

if __package__:
    from . import twelve_weight_specific as t
    from . import initial_weight_specific as upper
else:
    import twelve_weight_specific as t
    import initial_weight_specific as upper
c = t.c
A = 722283000
CUTS = {8: 40, 9: 37, 10: 35, 11: 31, 12: 28, 13: 23}
GRADES = {25: 95, 26: 93, 27: 88}


@contextmanager
def parameters():
    old = t.A, t.G
    t.A, t.G = A, A - c.D + 4
    try:
        with t.parameters():
            yield
    finally:
        t.A, t.G = old


def primary_and_census():
    primary = []
    for w, d in CUTS.items():
        scope = {(ww, dd) for _, ww, dd in c.TERMINAL if ww >= w and dd >= d}
        primary.append(c.primary(w, d, 3 * d, c.CUTS[w][1], scope))
    old = {
        x
        for x in c.TERMINAL
        if not any(x[1] >= w and x[2] >= d for w, d in c.ORIGINAL_CUTS.items())
    }
    live = {
        x
        for x in c.TERMINAL
        if not any(x[1] >= w and x[2] >= d for w, d in CUTS.items())
    }
    extra = live - old
    expected = (
        {(1, 8, d) for d in (38, 39)}
        | {(1, 9, d) for d in (35, 36)}
        | {(q, 10, d) for q in (1, 2) for d in (32, 33, 34)}
        | {(q, 11, d) for q in (1, 2) for d in (29, 30)}
        | {(q, 12, d) for q in (1, 2) for d in (25, 26, 27)}
        | {(q, w, 22) for w in (13, 14, 15) for q in range(1, 3 if w == 13 else 4)}
    )
    c.require(
        len(c.TERMINAL) == 268
        and len(old) == 68
        and old <= live
        and extra == expected
        and len(live) == 96,
        "initial census",
    )
    affine = []
    for q, w, d in sorted(extra):
        if w >= 12:
            continue
        W, V, cc = 120492, 188109, 24727
        Z, _, _ = c.dimensions(W, V, cc)
        Y, _, _ = c.dimensions(W - w, V - d, cc - q)
        rho = 98 * Y // (100 * (Z - Y))
        # Fixed reference marking chooses an integer centre, not a proof assumption.
        j = round(c.F(d * c.D - w + (722000000 - c.D + 4), 722000000))
        rec = c.affine(q, w, d, (140000, W, V, cc), j, rho)
        c.require(
            rec == c.affine(q, w, d, (140000, W, V, cc), j, rho, 100003),
            "affine specializations",
        )
        affine.append(rec)
        print("PASS bridge affine", q, w, d, rec["margin"], flush=True)
    c.require(len(affine) == 14, "affine coverage")
    return primary, affine, sorted(old)


def boundary_moments(*, section_limit=2):
    source = t.source_check()
    prices = c.moment_bank(True)
    records = []
    for d, g in GRADES.items():
        grade = c.primary(12, d, g, c.GRADE_SPEC, {(12, d)})
        patterns = checks = sections = 0
        least = 10**20
        exception_seen = False
        for r in range(4, 13):
            for d0 in range(r, d + 1):
                mu = max(3 * d, 3 * d0 + 2 * r)
                if mu >= g:
                    continue
                L = t.shifted_mass(d, mu)
                for part in c.parts(d0 - r):
                    if d == 25 and r == 9 and part == (1,) * 16:
                        exception_seen = True
                        continue
                    states = c.data(r, part)
                    best = None
                    for rr in [r] + list(range(3, r)):
                        if any(
                            (c.BANDS[rr] + (0,) * 40)[h] > (c.BANDS[r] + (0,) * 40)[h]
                            for h in range(r + 1)
                        ):
                            continue
                        co = prices.get((rr, part)) or c.default(part, c.data(rr, part))
                        co = co.copy()
                        co[1] += (r - rr) * c.M
                        B, Q, n = c.row(r, part, co, states)
                        seq = t.schedule(B - 3, Q, L, source)
                        if seq and (best is None or len(seq) < len(best[0])):
                            best = (seq, B, Q, n)
                    c.require(best is not None, ("bridge moment", d, d0, r, part))
                    seq, B, Q, n = best
                    c.require(seq[-1][1] == 0, "range coverage")
                    previous = seq[0][1]
                    for pr, end in seq[1:]:
                        least = min(
                            least, (B - 3 - c.N * Q * c.F(pr, 10**7) - previous) // 1
                        )
                        previous = end
                    patterns += 1
                    checks += n
                    sections = max(sections, len(seq))
        c.require(
            patterns == {25: 1716, 26: 1945, 27: 1569}[d] and 2 <= sections <= section_limit,
            "boundary census",
        )
        c.require(exception_seen == (d == 25), "single signed exception coverage")
        signed = signed_squarefree() if d == 25 else None
        charge = c.charge(d, 12, sections * c.SPEC[2], sections * c.SPEC[1]) + 2 * d
        c.require(
            charge < c.REMAINING and sections * max(c.SPEC[1:3]) < c.D + 1 - 2600,
            "boundary degree and charge",
        )
        rec = {
            "d": d,
            "q": [1, 2],
            "grade": grade,
            "patterns": patterns,
            "states": checks,
            "sections": sections,
            "least_moment_floor": int(least),
            "signed": signed,
            "section_charge": charge,
            "population_bound": max(charge, grade["charge"]),
        }
        records.append(rec)
        print("PASS bridge weight twelve", rec, flush=True)
    return records


def signed_squarefree(*, last_cap=15834):
    d, r = 25, 9
    part = (1,) * 16
    sp = (100000, 78696, 137768, last_cap, 485330)
    m, W, V, cc, H = sp
    co = (32207204, 0, c.M)
    bill, local = c.local_prices(r, part, -1, 0, co)
    rows = []
    for q, grade in ((q, g) for q in (1, 2) for g in (93, 94)):
        vals = []
        for k in (101, 100003):
            Z, T, U = c.dimensions(W, V, cc, H, k)
            Y, tt, uu = c.dimensions(W - 12, V - d, cc - q, H - grade, k)
            R = c.rank(m, W, V, cc, H, k)
            rr = c.rank(m, W - 12, V - d, cc - q, H - grade, k)
            z = rr - c.rank(m - 1, W - 12, V - d, cc - q, H - grade, k)
            F0 = (
                m * A * (Z - Y)
                - c.D * (T - tt)
                + U
                - uu
                + (d * c.D - 12) * Y
                - c.N * (R - rr)
            )
            b = max(0, max(c.ceil(c.F(c.M * z * g, Y)) - v for g, v in local.items()))
            c.require(0 < z <= Y, "signed height allowance")
            gap = (c.M * F0 - Y * (bill + c.N * b)) // (c.M * Y)
            vals.append((F0, Y, z, b, gap))
        c.require(vals[0] == vals[1] and vals[0][-1] > 0, "squarefree boundary")
        rows.append({"q": q, "grade": grade, "margin": vals[0][-1]})
    c.require(
        4 * cc <= W <= V < c.D + 1 - 2600 and m > d + 12 and m * c.N + 5 < c.BUDGET,
        "squarefree source guards",
    )
    print("PASS bridge squarefree", rows, flush=True)
    return rows


def verify(part="all"):
    report = {
        "hits": A,
        "scope": "Six initial exclusions only, leaving exactly the former 68 triples; not a whole list bound.",
    }
    t.band_checks()
    if part in ("initial", "all"):
        report["upper_boundary"] = upper.moments(degrees=(22,))
    with parameters():
        if part in ("initial", "all"):
            p, a, live = primary_and_census()
            report.update(primary=p, affine=a, remaining=live)
        if part in ("boundary", "all"):
            report["boundary"] = boundary_moments()
    return report


def main():
    p = argparse.ArgumentParser(description=__doc__, allow_abbrev=False)
    p.add_argument("--part", choices=("initial", "boundary", "all"), default="all")
    p.add_argument("--report")
    args = p.parse_args()
    report = verify(args.part)
    if args.report:
        Path(args.report).write_text(json.dumps(report, indent=2) + "\n")


if __name__ == "__main__":
    main()
