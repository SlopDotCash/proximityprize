"""Grade-aware monomial bounds for the half-rate LIST problem."""

from unittest.mock import patch

from . import content_reserve_half as old
from .content_reserve_half import D, M, N, c, check, compare, ib, old_primary, t

A = 722278000


def primary(w, d, g, sp, scope):
    if (w, d, g) == (11, 31, 93):
        # The 31st degree needs a distinct affine comparison. Use the larger
        # charge for the union of it with the parent primary region.
        larger = old_primary(11, 32, 96, sp, {(a, b) for a, b in scope if b >= 32})
        extra = []
        for q in (1, 2):
            W, V, cc = 120492, 188109, 24727
            Z, _, _ = c.dimensions(W, V, cc)
            Y, _, _ = c.dimensions(W - 11, V - 31, cc - q)
            rho = 98 * Y // (100 * (Z - Y))
            row = c.affine(q, 11, 31, (140000, W, V, cc), 23, rho)
            check(
                row == c.affine(q, 11, 31, (140000, W, V, cc), 23, rho, 100003),
                "affine 31",
            )
            extra.append(row)
        cost = max(larger["charge"], *(row["charge"] for row in extra))
        # A higher weight at degree 31 is already under the (12,28) cut.
        cost = max(
            cost,
            *(
                c.charge(dd, ww, c.CUTS[12][1][2], c.CUTS[12][1][1])
                for ww, dd in scope
                if dd == 31 and ww >= 12
            ),
        )
        check(cost < c.REMAINING, "primary cover")
        return {"w": w, "d": d, "charge": cost, "affine31": extra, "larger": larger}
    if (w, d, g) == (12, 25, 93):
        slope = (2, 1)
        E = 900000000
    elif (w, d, g) == (12, 25, 95):
        slope = (5, 6)
        E = D // 2
    elif (w, d, g) == (12, 26, 93):
        return old.primary(w, d, g, sp, scope)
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


def exception(d, grade):
    r, w = 9, 12
    part = (1,) * 16
    check(0 <= d - r - len(part) <= 1 and 1 in part, "no discarded groups")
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
    E = 900000000 if d == 25 else 2 * D // 3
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
            raw = M * F0 - Y * (bill + M * (d - 25) * D + N * b)
            gain = (N - (d - 25) * D - E) * (b - b0) * Y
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


def highest_length():
    # The first coefficient of a monomial with t=25, x=10 bounds all
    # contacts outside its ordinary coefficient roots by 15.
    d, w = 25, 12
    W, V, cc = 120492, 188109, 24727
    m = 140000
    E = D // 2
    check(4 * cc <= W <= V and W <= c.SPEC[1] and V <= c.SPEC[2], "affine caps")
    out = []
    for q in (1, 2):

        def rec(k, q=q):
            Z, T, U = c.dimensions(W, V, cc, None, k)
            Y, t, u = c.dimensions(W - w, V - d, cc - q, None, k)
            z = Z - Y
            rho = 98 * Y // (100 * z)
            b = m + 19 * rho
            sigma = Y - rho * z
            check(
                0 < rho
                and 0 < sigma
                and b > (rho + 1) * (d + w)
                and b * N + 5 < c.BUDGET,
                "order guards",
            )
            delta = d * D - w
            left = (
                (A * b - rho * (delta + A - D + 4)) * z
                - D * (T - t)
                + U
                - u
                + delta * Y
            )
            costs = [
                c.rank(b - rho * g, W, V, cc, None, k)
                - c.rank(b - (rho + 1) * g, W - w, V - d, cc - q, None, k)
                for g in range(d + w + 1)
            ]
            raw = left - N * max(costs)
            loss = max(costs) - max(costs[:16])
            margin = raw + (N - E) * loss
            check(margin > 0, ("highest length", q, margin))
            return {
                "q": q,
                "b": b,
                "rho": rho,
                "sigma": sigma,
                "z": z,
                "costs": costs,
                "raw": raw,
                "loss": loss,
                "margin": margin,
            }

        row = rec(101)
        check(row == rec(100003), "highest specializations")
        out.append(row)
    return out


def boundary(d, cut):
    grade = primary(12, d, cut, c.GRADE_SPEC, {(12, d)})
    high = []
    signed = []
    top = []
    if d == 25:
        high = [primary(12, 25, g, c.GRADE_SPEC, {(12, 25)}) for g in (93, 95)]
        signed = [exception(25, g) for g in (93, 94, 95)]
        top = highest_length()
    if d == 26:
        high = [primary(12, 26, 93, c.GRADE_SPEC, {(12, 26)})]
        signed = [exception(26, g) for g in (93, 94)]
    source = t.source_check()
    prices = c.moment_bank(True)
    extras = patterns = states_n = sections = 0
    least = 10**20
    special = 0
    for r in range(4, 13):
        for d0 in range(r, d + 1):
            mu = max(3 * d, 3 * d0 + 2 * r)
            if mu >= cut:
                continue
            L = t.shifted_mass(d, mu)
            for part in c.parts(d0 - r):
                if (d in (25, 26) and r == 9 and part == (1,) * 16) or (
                    d == 25 and r == 10 and part == (1,) * 11 + (2,) * 2
                ):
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
                extras += mu >= {25: 95, 26: 94, 27: 88}[d]
                states_n += n
                sections = max(sections, len(seq))
    print("CENSUS", d, patterns, extras, sections, special, flush=True)
    check(
        sections > 0
        and (patterns, extras, special)
        == {25: (1735, 19, 2), 26: (2046, 62, 1), 27: (1829, 260, 0)}[d],
        "new census",
    )
    charge = c.charge(d, 12, sections * c.SPEC[2], sections * c.SPEC[1]) + 2 * d
    check(
        charge < c.REMAINING and sections * max(c.SPEC[1:3]) < D + 1 - 2600,
        "section guards",
    )
    print("PASS expanded grade", patterns, states_n, sections, least, flush=True)
    return {
        "d": d,
        "top": top,
        "q": [1, 2],
        "grade": grade,
        "high": high,
        "patterns": patterns,
        "states": states_n,
        "sections": sections,
        "least_moment_floor": least,
        "signed": signed,
        "section_charge": charge,
        "population_bound": max(charge, grade["charge"], *(r["charge"] for r in high)),
    }


def initial():
    report = {"hits": A}
    check(
        ib.upper.A == 722000000 <= A and c.REMAINING == old.sc.REGULAR,
        "initial parameters",
    )
    t.band_checks()
    report["upper_boundary"] = ib.upper.moments(degrees=(22,))
    with patch.object(ib, "A", A), patch.object(c, "primary", primary), ib.parameters():
        p, a, live = ib.primary_and_census()
        report.update(primary=p, affine=a, remaining=live)
        report["boundary"] = [boundary(d, g) for d, g in ((25, 96), (26, 95), (27, 90))]
    return report
