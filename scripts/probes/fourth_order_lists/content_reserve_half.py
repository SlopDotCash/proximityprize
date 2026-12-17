"""Half-rate joint list certificate at 722,281,590 agreements.

Run as a package from the repository root. See content-reserve-half.md.
The geometric argument is written. Assertions are required by the
inherited checks.
"""

import argparse
import json
from multiprocessing import get_context
from pathlib import Path
from unittest.mock import patch

from . import initial_degree_bridge as ib
from . import switching_contact as sc

c = ib.c
t = ib.t
check = c.require
N, D, M = c.N, c.D, c.M
A = 722281590
fc = c.fc
old_primary = c.primary


def compare(spec, d, w, tilts, a=1, b=3, k=101, A=A):
    """Count the shifted mass with the externally checked excess bound."""
    m, W, V, c = spec
    gamma = A - D + 4
    y, i, j, s, r, l = (fc.LinearForm(e + (0,)) for e in fc.IDENTITY)
    x = i + j + s + r
    t = x + y
    p = i + 2 * j + 3 * s + 4 * r
    cuts = [t - V, p - W] + [u * t + v * x - h for u, v, h, g in tilts]
    box = [(0, V), (0, W), (0, W), (0, W), (0, c), (1, V)]
    Z, T, U = (fc.count(box, cuts + [l - f], k) for f in (1, t, p))
    R = fc.rank(m, W, V, c, tuple(row[:3] for row in tilts), k)[2]
    S = m * A * Z - D * T + U - N * R
    M = fc.count(
        box[:-1] + [(1, min(V // d, W // w, c))],
        [
            t + d * l - V,
            p + w * l - W,
            r + l - c,
            b * t + (b * d + a) * l - b * (m * A + W + gamma) // D,
        ]
        + [u * t + v * x + g * l - h for u, v, h, g in tilts],
        k,
    )
    return (S - 1) // M + 1 - gamma, Z, T, U, R, M


def primary(w, d, g, sp, scope):
    if (w, d, g) == (11, 31, 93):
        slope = (10, 29)
        E = 0
    elif (w, d, g) == (12, 26, 93):
        slope = (1, 1)
        E = 2 * D // 3
    else:
        return old_primary(w, d, g, sp, scope)
    c.source_guards(sp, c.A)
    a, b = slope
    check(a * D <= b * (c.A - D + 4 + E), "height inequality")

    def rec(k):
        return compare(sp[:4], d, w, [(3, 2, sp[-1], g)], a, b, k, c.A)

    value = rec(101)
    check(value == rec(100003), "second cone specialization")
    margin, Z, T, U, R, Y = value
    cost = max(c.charge(dd, ww, sp[2], sp[1]) for ww, dd in scope)
    check(0 < cost < c.REMAINING and margin > 0, ("primary", w, d, g, margin, cost))
    S = sp[0] * c.A * Z - D * T + U - N * R
    check(S > Y * (c.A - D + 4), "strict primary")
    if not E:
        check(
            (
                Z,
                T,
                U,
                R,
                S,
                Y,
                cost if len(scope) == 1 else c.charge(d, w, sp[2], sp[1]),
                margin,
            )
            == c.fc.comparison(sp, c.A, d, w, g, a, b, 101),
            "comparison",
        )
    print("PASS primary", w, d, g, margin, cost, flush=True)
    return {
        "w": w,
        "d": d,
        "grade": g,
        "minimum_excess": E,
        "support": sp,
        "height_slope": slope,
        "Z": Z,
        "P": T,
        "U": U,
        "rank": R,
        "surplus": S,
        "mass": Y,
        "margin": margin,
        "charge": cost,
    }


def exception():
    d, r, w, grade = 26, 9, 12, 93
    part = (1,) * 16
    check(d - r - len(part) == 1 and 1 in part, "no discarded groups")
    sp = (100000, 78696, 137768, 15834, 485330)
    c.source_guards(sp, c.A)
    check(
        sp[0] > d + w and sp[1] <= c.SPEC[1] and sp[2] <= c.SPEC[2],
        "signed source containment",
    )
    m, W, V, cc, H = sp
    co = (32207204, 0, M)
    bill, local = c.local_prices(r, part, -1, 0, co)
    states = c.states(r, part, -1, 0)
    check(max(g for g, h, cs in states if h == 0) == 16, "content-free loss band")
    E = 2 * D // 3
    rows = []
    for q in (1, 2):

        def rec(k, q=q):
            Z, T, U = c.dimensions(W, V, cc, H, k)
            Y, P, Q = c.dimensions(W - w, V - d, cc - q, H - grade, k)
            R = c.rank(m, W, V, cc, H, k)
            rr = c.rank(m, W - w, V - d, cc - q, H - grade, k)
            z = rr - c.rank(m - 1, W - w, V - d, cc - q, H - grade, k)
            check(0 < z <= Y, "height allowance")
            F0 = (
                m * c.A * (Z - Y) - D * (T - P) + U - Q + (d * D - w) * Y - N * (R - rr)
            )
            intercept = lambda lim: max(
                [0]
                + [
                    c.ceil(c.F(M * z * g, Y)) - price
                    for g, price in local.items()
                    if g <= lim
                ]
            )
            b = intercept(d + w)
            b0 = intercept(16)
            check(0 <= b0 <= b, "local saving")
            raw = M * F0 - Y * (bill + M * D + N * b)
            gain = (N - D - E) * (b - b0) * Y
            check(raw + gain > 0, ("priced content", q, raw, gain))
            return {
                "q": q,
                "Z": Z,
                "T": T,
                "U": U,
                "Y": Y,
                "P": P,
                "Q": Q,
                "R": R,
                "rr": rr,
                "z": z,
                "F0": F0,
                "b": b,
                "b0": b0,
                "raw": raw,
                "gain": gain,
                "floor": (raw + gain) // (M * Y),
                "old_floor": raw // (M * Y),
            }

        row = rec(101)
        check(row == rec(100003), "signed specializations")
        rows.append(row)
    print(
        "PASS signed rows",
        [(x["q"], x["old_floor"], x["floor"]) for x in rows],
        flush=True,
    )
    return {
        "support": sp,
        "co": co,
        "bill": bill,
        "states": len(states),
        "local": local,
        "rows": rows,
    }


def new_boundary():
    grade = primary(12, 26, 94, c.GRADE_SPEC, {(12, 26)})
    high = primary(12, 26, 93, c.GRADE_SPEC, {(12, 26)})
    signed = exception()
    source = t.source_check()
    prices = c.moment_bank(True)
    extras = patterns = states_n = sections = 0
    least = 10**20
    special = 0
    for r in range(4, 13):
        for d0 in range(r, 27):
            mu = max(78, 3 * d0 + 2 * r)
            if mu >= 94:
                continue
            L = t.shifted_mass(26, mu)
            for part in c.parts(d0 - r):
                if r == 9 and part == (1,) * 16:
                    special += 1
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
                    co[1] += (r - rr) * M
                    B, Q, n = c.row(r, part, co, states)
                    seq = t.schedule(B - 3, Q, L, source)
                    if seq and (best is None or len(seq) < len(best[0])):
                        best = (seq, B, Q, n)
                check(best is not None, ("missing moment", r, part))
                seq, B, Q, n = best
                check(seq[-1][1] == 0, "range coverage")
                previous = seq[0][1]
                for pr, end in seq[1:]:
                    least = min(least, (B - 3 - N * Q * c.F(pr, 10**7) - previous) // 1)
                    previous = end
                patterns += 1
                extras += mu == 93
                states_n += n
                sections = max(sections, len(seq))
    check((patterns, extras, sections, special) == (1984, 39, 2, 1), "new census")
    charge = c.charge(26, 12, sections * c.SPEC[2], sections * c.SPEC[1]) + 52
    check(
        charge < c.REMAINING and sections * max(c.SPEC[1:3]) < D + 1 - 2600,
        "section guards",
    )
    print("PASS expanded grade", patterns, states_n, sections, least, flush=True)
    return {
        "d": 26,
        "q": [1, 2],
        "grade": grade,
        "high": high,
        "patterns": patterns,
        "states": states_n,
        "sections": sections,
        "least_moment_floor": least,
        "signed": signed,
        "section_charge": charge,
        "population_bound": max(charge, grade["charge"], high["charge"]),
    }


def initial():
    print("initial marking", sc.HITS, flush=True)
    with (
        patch.object(ib, "A", sc.HITS),
        patch.object(c, "primary", primary),
        patch.object(ib, "GRADES", {25: 95, 27: 88}),
    ):
        report = ib.verify()
        with ib.parameters():
            report["boundary"].insert(1, new_boundary())
        check(
            ib.upper.A == 722000000 <= sc.HITS and c.REMAINING == sc.REGULAR,
            "initial assumptions",
        )
        return report


def low_part():
    from . import fibre_low_weight as low

    nr = low.af.s.nr
    base = nr.schedule
    changes = []

    def schedule(source, B, q, L, *args, **kw):
        out = base(source, B, q, L, *args, **kw)
        if out or args or kw or q != 29:
            return out
        if L != nr.mass(25, 87):
            return out
        out = base(source, B, q, L, safety=2000)
        if out:
            changes.append({"source": source, "B": B, "q": q, "L": L, "rows": out})
            print("PASS adjusted 19 roots", len(out), flush=True)
        return out

    sc.HITS = A
    with patch.object(nr, "schedule", schedule):
        result = sc.low_part()
    sc.require(len(changes) == 1, "single additional schedule")
    result["adjusted19"] = changes[0]
    return result


def worker(piece):
    sc.HITS = A
    if piece == "initial":
        return initial()
    if piece == "low":
        return low_part()
    return sc.part(piece)


def main():
    p = argparse.ArgumentParser(description=__doc__, allow_abbrev=False)
    p.add_argument("--jobs", type=int, choices=range(1, 9), default=3)
    p.add_argument("--report", type=Path)
    args = p.parse_args()
    check(__debug__, "inherited checks require assertions enabled")
    sc.histogram.controls()
    pieces = sc.base.PIECES
    with get_context("spawn").Pool(args.jobs, maxtasksperchild=1) as pool:
        records = pool.map(worker, pieces, chunksize=1)
    result = sc.base.combine(dict(zip(pieces, records, strict=True)), A, N - A + 1)
    if args.report:
        args.report.write_text(
            json.dumps(result, indent=2, default=sc.cone.json_default) + "\n"
        )


if __name__ == "__main__":
    main()
