"""Retained coefficient grades and priced boundary comparisons.

Complete written LIST comparison at 722250000 agreements, with exact replay.
The geometric assembly is not formalized here. Assertions must remain enabled.
"""

import argparse
import json
from collections import Counter, defaultdict
from fractions import Fraction as F
from math import ceil
from multiprocessing import get_context
from pathlib import Path
from unittest.mock import patch
from scripts.probes import probe_joint_boundary_list as j

N, D, REGULAR = j.N, j.D, j.REGULAR
require = j.require
comparison, checked, moments, rank = j.comparison, j.checked, j.moments, j.rank
previous = j.previous
RESERVED, CUTOFF_SUPPORT, LOW23 = j.RESERVED, j.CUTOFF_SUPPORT, j.LOW23
MOMENT_SOURCE = j.MOMENT_SOURCE
HITS = 722250000


NEW_MOMENT_PRICES = {
    (6, (1,) * 19): (
        (8254944260, -18960556622, 28067927423, 25741478, 73306789),
        (2163679720, -1325600637, 14956008316, 26837348, 27539585),
    ),
    (8, (1,) * 15): (
        (983887993, 1524458918, 12991653250, 35714285, 0),
        (975387089, 1545600791, 12979012281, 35714285, 0),
    ),
}


def excess_cutoff(A, raw):
    """Search height-cut prices, including admissible negative debit prices."""
    costs = raw["costs"]
    sigma = raw["excess_coefficient"]
    s = raw["rho"] * raw["z"]
    candidates = {F(-s), F(0)}
    candidates.update(
        F(y - x, k - i) for i, x in enumerate(costs) for k, y in enumerate(costs) if k > i
    )
    budget = raw["d"] * D - raw["w"] + A - D + 4
    M = max(costs)
    out = []
    for p in candidates:
        if not -s <= p < sigma:
            continue
        mt = max(v - p * g for g, v in enumerate(costs))
        margin = raw["left"] - (N - A) * M - A * mt - p * budget
        cut = max(0, (-margin) // (sigma - p) + 1)
        require(margin + (sigma - p) * cut > 0, "strict height exclusion")
        out.append((cut, p, margin, mt))
    cut, p, margin, mt = min(out)
    require(0 <= s + p < raw["Y"], "nonnegative total height price")
    return dict(cutoff=cut, price=p, margin=margin, slope=sigma - p, maximum=M, tilted=mt)


def weighted(low):
    """Group alternative coefficient patterns by their forced actual grade."""
    u = low.af.u
    er = u.er
    nw = u.nw
    old = {**nw.ROWS, **er.hp.EXTRA}
    previous_rows = json.loads(Path(er.__file__).with_suffix(".json").read_text())["weighted"]
    extra = json.loads(Path(u.__file__).with_suffix(".json").read_text())
    bank = {(r, tuple(part)): row for r, part, row in previous_rows + extra}
    mass = low.cd.mass
    for d in (21, 22):
        groups = defaultdict(list)
        excluded = {(8, part) for degree, part, *_ in u.DIRECT if degree == d}
        for r in range(3, 9):
            for size in range(d - r + 1):
                for part in nw.parts(size):
                    if 1 in Counter(part).values():
                        continue
                    key = r, part
                    if key in excluded:
                        excluded.remove(key)
                        continue
                    row = old[r, "".join(map(str, part))] if r + size <= 17 else bank[key]
                    require(all(type(x) is int for x in row), "exact coefficient prices")
                    B, _ = nw.check_row(r, part, row)
                    grade = max(3 * d, 3 * (r + size) + 2 * r)
                    groups[grade].append((B, row[2], r, part))
        require(
            not excluded and sum(map(len, groups.values())) == {21: 790, 22: 984}[d],
            "complete retained inventory",
        )
        longest = None
        for grade, values in sorted(groups.items()):
            curves = {(B, Q) for B, Q, *_ in values}

            def graded_mass(sp, dd, w, q, g):
                require((dd, w, q, g) == (d, 8, 1, 3 * d), "graded mass call")
                return mass(sp, dd, w, q, grade)

            with patch.object(low.cd, "mass", graded_mass):
                u.intervals(d, curves)
            rec = low.REPORT["curvature_schedules"][-1]
            rec.update(degree=d, grade=grade, patterns=len(values))
            length = len(rec["rows"])
            low.REPORT.setdefault("retained_grade_groups", []).append(
                [d, grade, len(values), length]
            )
            if longest is None or length > longest[0]:
                longest = (length, grade, curves)
        # The inherited population calculation reads schedules[d]. Restore the
        # longest alternative after checking every group, so it pays the maximum.
        length, grade, curves = longest

        def graded_mass(sp, dd, w, q, g):
            return mass(sp, dd, w, q, grade)

        with patch.object(low.cd, "mass", graded_mass):
            u.intervals(d, curves)
        require(
            len(low.REPORT["curvature_schedules"][-1]["rows"]) == length, "maximal section charge"
        )
        print("PASS retained grades", d, len(groups), length, u.cost(d), flush=True)


def reserved(low, cutoff, *, exact_degree=False):
    """The sharp Newton cap, with a newly balanced boundary support."""
    er, ep = low.af.er, low.ep
    m, W, v, c, H = RESERVED
    require(W <= low.SOURCE8[1] and v <= low.SOURCE8[2], "reserved section already charged")
    require(4 * c <= W <= v < D + 1 - 2600 and 2 * m * N + 5 < ep.BUDGET, "reserved guards")
    _, ds, _, states, _ = er.ceilings(8, (1,) * 13)
    require(ds == [13] and len(states) == 1992, "Newton coverage")
    previous.newton_controls(low, states)
    require(max(16 * g - 38 * h - cs[0] for g, cs, h in states) == 162, "sharp Newton cap")
    sp = (W, v, c, ((2, 1, H),))
    Z, T, U = moments(*sp, 101)
    require((Z, T, U) == moments(*sp, 100003), "reserved source moments")
    R = rank(m, *sp, 101)
    require(R == rank(m, *sp, 100003), "reserved source rank")
    # At r=w=8 only Y1^8 has this positive length. In the 1^13 pattern
    # one spare degree cannot be a discarded group of multiplicity >= 2.
    # Thus Y1^8 has ordinate degree exactly 13, ruling out grade 52.
    if exact_degree:
        require(22 - 8 - ds[0] == 1 and 2 * (8 + ds[0]) + 8 == 50, "degree 13")
    for mu in ((50, 51) if exact_degree else (50, 51, 52)):
        if mu == 52:
            cb, cW, cV, cc, cH, crho = LOW23
        else:
            cb, cW, cV, cc, cH, crho = 320975, 215150, 338525, 45155, 794000, 4175
        require(cW <= low.SOURCE8[1] and cV <= low.SOURCE8[2], "graded cutoff source charge")
        cr = comparison(low.A, 22, 8, 1, (cW, cV, cc, ((2, 1, cH),)), (cb, crho), (mu,))
        require(
            cr
            == comparison(low.A, 22, 8, 1, (cW, cV, cc, ((2, 1, cH),)), (cb, crho), (mu,), 100003),
            "graded cutoff dual counts",
        )
        require(cr["excess_coefficient"] > 0, "graded cutoff slope")
        cut_price = excess_cutoff(low.A, cr)
        actual_cutoff = cut_price["cutoff"]
        local_cutoff = min(cutoff, max(0, actual_cutoff))
        low.REPORT.setdefault("graded_cutoffs", []).append(
            dict(grade=mu, cutoff=actual_cutoff, price=cut_price, raw=cr)
        )
        mp = (W - 8, v - 22, c - 1, ((2, 1, H - mu),))
        require(H - mu >= 2 * (v - 22) and 4 * (c - 1) <= W - 8 <= v - 22, "reserved multiplier")
        Y, t, u = moments(*mp, 101)
        require((Y, t, u) == moments(*mp, 100003) and Z > Y > 0, "reserved quotient")
        r = rank(m - 17, *mp, 101)
        s = r - rank(m - 18, *mp, 101)
        o = R - r - 17 * s
        require(
            all(rank(m - j, *mp, 101) == rank(m - j, *mp, 100003) for j in (17, 18)),
            "reserved ranks",
        )
        require(0 <= s <= Y and 38 * s >= 16 * Y, "content and pair height prices")
        debit = max(16 * (o + s * g) - s * (38 * h + cs[0]) for g, cs, h in states)
        require(debit == 16 * o + 162 * s, "sharp priced debit")
        left = m * low.A * (Z - Y) - D * (T - t) + U - u + (21 * D - 8) * Y
        surplus = 16 * left - s * 156 * D - N * debit - (38 * s - 16 * Y) * (local_cutoff + D)
        require(surplus > 0, ("reserved grade", mu))
        r = dict(
            grade=mu,
            Z=Z,
            T=T,
            U=U,
            Y=Y,
            Tprime=t,
            Uprime=u,
            rank=R,
            slope=s,
            offset=o,
            debit=debit,
            cutoff=local_cutoff,
            surplus=surplus,
            floor=surplus // (16 * Y),
            support=RESERVED,
        )
        low.REPORT.setdefault("joint_reserved", []).append(r)
        low.REPORT.setdefault("graded_reserved", []).append([mu, r["floor"], len(states)])
        print("PASS reserved", mu, r["floor"], flush=True)


def low_part(A, *, exact_degree=False):
    from scripts.probes.fourth_order_lists import fibre_low_weight as low

    e = low.af.e
    old_affine = e.affine
    old_cost = e.cost
    old_schedule = low.cd.schedule
    from scripts.probes.fourth_order_lists import joint_caps_half as switching

    target = (6, (1,) * 11 + (2,) * 3)

    def schedule(src, curves, mass, hits, order, **kwargs):
        selected = None
        alternatives = {target: switching.MOMENT_PRICES, **NEW_MOMENT_PRICES}
        for pattern, prices in alternatives.items():
            B, Q, _ = low.fm.row(*pattern, low.fm.CERTIFICATES[pattern], hits)
            if curves == [(B, Q)]:
                fresh = [low.fm.row(*pattern, co, hits) for co in prices]
                expected = (
                    7849 if pattern == target else 4994 if pattern == (6, (1,) * 19) else 3534
                )
                require(all(n == expected for _, _, n in fresh), "full switching states")
                curves = [(b, q) for b, q, _ in fresh]
                seq, selected = switching.switching_schedule(src, curves, mass, hits, order)
                low.REPORT.setdefault("switching_choices", {})[str(pattern)] = selected
                break
        if selected is None:
            seq = old_schedule(src, curves, mass, hits, order, **kwargs)
        if not seq:
            return seq
        Z, S, J, K, ell = src
        gap = hits - D + 4
        require(seq[0][0] == 0 and seq[0][2] is None, "initial moment row")
        bound = seq[0][1]
        require(S > (gap - bound) * mass, "independent initial moment inequality")
        for step, (price, nextbound, _, _) in enumerate(seq[1:]):
            V = F(price, 10**7)
            require(0 < V <= F(1, 144) and 0 <= nextbound < bound, "moment descent")
            active = curves if selected is None else [curves[selected[step]]]
            require(all(B - N * Q * V > bound for B, Q in active), "independent curve overlap")
            T = S + (int(N * ell * V) - hits) * Z - N * (J * ell**2 * V / 2 + F(K * ell, 12))
            require(T > (gap - nextbound) * mass, "independent moment interpolation")
            bound = nextbound
        require(bound == 0, "complete moment descent")
        low.REPORT.setdefault("curvature_schedules", []).append(
            dict(
                source=src,
                curves=curves,
                mass=mass,
                hits=hits,
                order=order,
                rows=seq,
                selected=selected,
            )
        )
        return seq

    old_signed = low.af.s.old.signed

    def signed(d, w, q, r, part, mu, row):
        if (d, w, r, part) == (24, 10, 8, (1,) * 8 + (2,) * 4):
            row = [
                (100000, 84026, 135988, 16964, 480000),
                -1,
                [[64766628, 0, 323833141, 0, 0, 10**9]],
            ]
            low.REPORT.setdefault("coefficient_overrides", {})[str((d, w, q, r, part, mu))] = row
        return old_signed(d, w, q, r, part, mu, row)

    cm, cW, cV, cc, cj, crho = CUTOFF_SUPPORT
    cutoff_raw = comparison(A, 22, 8, 1, (cW, cV, cc, ()), (cm + cj * crho, crho), ())
    require(
        cutoff_raw == comparison(A, 22, 8, 1, (cW, cV, cc, ()), (cm + cj * crho, crho), (), 100003),
        "cutoff dual counts",
    )
    require(cutoff_raw["excess_coefficient"] > 0, "cutoff excess slope")
    cutoff = (N * max(cutoff_raw["costs"]) - cutoff_raw["left"]) // cutoff_raw[
        "excess_coefficient"
    ] + 1
    b, W, V, c, H, rho = LOW23

    def affine(d, grade=None, **kwargs):
        if d == 24:
            r = checked(kwargs["A"], 24, 8, 1, (120992, 186909, 25727, ()), (180914, 2273), ())
            low.REPORT["joint_affine24"] = r
            return max(1, r["surplus"] // r["denominator"])
        if d != 23 or grade not in (52, 53, 54):
            return old_affine(d, grade, **kwargs)
        r = checked(kwargs["A"], 23, 8, 1, (W, V, c, ((2, 1, H),)), (b, rho), (grade,))
        low.REPORT.setdefault("joint_affine23_rows", []).append(r)
        print("PASS new affine23", r["least_integer_marking"], flush=True)
        return max(1, r["surplus"] // r["denominator"])

    def cost(d, schedules=e.SCHEDULES):
        old = old_cost(d, schedules)
        if d == 24:
            return max(old, e.er.prior.charge(24, 8, 186909, 120992))
        return max(old, e.er.prior.charge(23, 8, V, W)) if d == 23 else old

    with (
        patch.dict(e.AFFINE, {22: CUTOFF_SUPPORT}),
        patch.object(e, "affine", affine),
        patch.object(e, "cost", cost),
        patch.object(
            low, "graded_reserved", lambda cutoff: reserved(low, cutoff, exact_degree=exact_degree)
        ),
        patch.object(low, "SOURCEM", MOMENT_SOURCE),
        patch.object(low.cd, "schedule", schedule),
        patch.object(low.af.u, "weighted", lambda: weighted(low)),
        patch.object(low.af.s.old, "signed", signed),
        patch.dict(low.fm.CERTIFICATES, {p: co[0] for p, co in NEW_MOMENT_PRICES.items()}),
    ):
        # Check exactly the 55 finite cases consumed by the assembly. The
        # initial component independently covers their complement; its stronger
        # degree cuts replace the three unused cuts in low.verify.
        low.A, low.G = A, A - D + 4
        low.REPORT.clear()
        low.SIGNED_CAPS.clear()
        low.base.REPORT.clear()
        require(6 * A >= N and 10 * (A - D - 1) >= N, "geometric marking guards")
        with patch.object(low.ep.hl, "count", low.signed.dp.cached_counter()):
            low.fm.controls()
            cover = low.weights_eight_ten()
        low.REPORT["scope"] = (
            "Exactly 55 finite terminal triples; no standalone low-weight degree cuts"
        )
    require(len(cover) == 55 and len(low.REPORT["moment_rows"]) == 1208, "low coverage")
    require(cutoff == low.REPORT["weight_eight_cutoff"], "independent exact height cutoff")
    low.REPORT["cutoff_certificate"] = cutoff_raw
    low.REPORT["refined_moment_support"] = MOMENT_SOURCE
    require(max(n for _, n in low.REPORT["moment_rows"]) <= 100, "actual section budget")
    require(low.REPORT["remaining_population"] == REGULAR, "retained population")
    # The larger degree-22 cutoff source is inside SOURCE8's charged caps.
    require(
        CUTOFF_SUPPORT[1] <= low.SOURCE8[1] and CUTOFF_SUPPORT[2] <= low.SOURCE8[2],
        "cutoff source charge",
    )
    return low.REPORT


def boundary(A, specs=((25, 95, 3420000), (26, 93, 3450000), (27, 88, 3480000))):
    """Independent direct comparisons for the three weight-12 boundary regions."""
    out = []
    for d, lo, H, *end in specs:
        for q in (1, 2):
            for grade in range(lo, (end[0] + 1 if end else 3 * d + 25)):
                W, V, c, b = 577460, 980545, 118635, 907750
                caps = ((3, 2, H),)
                Z, _, _ = moments(W, V, c, caps, 101)
                Y, _, _ = moments(W - 12, V - d, c - q, ((3, 2, H - grade),), 101)
                rho = 99 * Y // (100 * (Z - Y))
                result = checked(A, d, 12, q, (W, V, c, caps), (b, rho), (grade,))
                bill = ceil(F(8, 3) * (D + 81) ** 3 * F(j.a.fc.phi288(d, 13, d, 12, V, W), 288))
                require(bill < REGULAR, "boundary population")
                result.update(degree=d, q=q, grade=grade, charge=bill)
                out.append(result)
                print(
                    "PASS direct boundary", d, q, grade, result["least_integer_marking"], flush=True
                )
    require(
        len(out) == sum(2 * ((end[0] + 1 if end else 3 * d + 25) - lo) for d, lo, H, *end in specs),
        "complete boundary grades",
    )
    return dict(
        hits=A,
        rows=out,
        endpoint=max(r["least_integer_marking"] for r in out),
        maximum_charge=max(r["charge"] for r in out),
    )


DEGREE25_PRICES = (
    (
        6,
        (1,) * 11 + (2,) * 4,
        (100000, 80000, 134800, 16000, 474000),
        (39302345, 0, 330428850, 0, 0, 1000000000),
    ),
    (
        8,
        (1,) * 11 + (2,) * 3,
        (100000, 84026, 135988, 16964, 480000),
        (46248960, 0, 246657737, 0, 308329788, 1000000000),
    ),
    (9, (1,) * 16, (200000, 168052, 271976, 33928, 950000), (32557366, 0, 1000000000)),
)


def degree25(A):
    from scripts.probes.fourth_order_lists import graded_eleven as ge

    old = ge.Replay.candidates

    def candidates(self, d, r, p):
        for rr, pp, sp, co in DEGREE25_PRICES:
            if (r, p) == (rr, pp):
                yield [list(sp), -1, [list(co)], "exact"]
        yield from old(self, d, r, p)

    with patch.object(ge.Replay, "candidates", candidates):
        rows, used = ge.verify(A, degrees=(25,))
    require(len(rows) == 1 and not rows[0]["failed"], "complete degree25")
    return dict(hits=A, rows=rows, used=used)


INITIAL_CUTS = {8: 41, 9: 38, 10: 36, 11: 33, 12: 29, 13: 25}
TOP_CUTS = {**INITIAL_CUTS, 9: 39, 12: 30}
BOUNDARY_GRADES = {25: 95, 26: 92, 27: 88, 28: 88}


def initial_primary(A, cuts=INITIAL_CUTS):
    from scripts.probes.fourth_order_lists import initial_degree_bridge as b

    c = b.c
    out = []
    with patch.object(b, "A", A), b.parameters():
        for w, d in cuts.items():
            scope = {(ww, dd) for _, ww, dd in c.TERMINAL if ww >= w and dd >= d}
            out.append(c.primary(w, d, 3 * d, c.CUTS[w][1], scope))
    return dict(hits=A, primary=out)


def initial_affine(A, cuts=INITIAL_CUTS):
    from scripts.probes.fourth_order_lists import graded_moments as c

    old = {
        x
        for x in c.TERMINAL
        if not any(x[1] >= w and x[2] >= d for w, d in c.ORIGINAL_CUTS.items())
    }
    live = {
        x for x in c.TERMINAL if not any(x[1] >= w and x[2] >= d for w, d in cuts.items())
    }
    keys = sorted(x for x in live - old if x[1] <= 11 or x[1:] == (12, 29))
    out = []
    for q, w, d in keys:
        if w == 12:
            W, V, cc, order = 577460, 980545, 118635, 734000
        else:
            W, V, cc, order = 120492, 188109, 24727, 140000
        Z, _, _ = moments(W, V, cc, (), 101)
        Y, _, _ = moments(W - w, V - d, cc - q, (), 101)
        rho = 98 * Y // (100 * (Z - Y))
        centre = round(F((d - 1) * D + A - w + 4, A))
        b = order + rho * centre
        row = checked(A, d, w, q, (W, V, cc, ()), (b, rho), ())
        bill = ceil(F(8, 3) * (D + 81) ** 3 * F(j.a.fc.phi288(d, w + 1, d, w, V, W), 288))
        require(bill < REGULAR, "initial affine charge")
        row.update(q=q, w=w, d=d, charge=bill)
        out.append(row)
        print("PASS initial affine", q, w, d, row["least_integer_marking"], flush=True)
    return dict(hits=A, rows=out, remaining=sorted(old))


def upper(A):
    from scripts.probes.fourth_order_lists import initial_weight_specific as u

    c = u.c
    t = u.t
    out = []
    with patch.multiple(u, A=A, G=A - D + 4), patch.multiple(t, A=A, G=A - D + 4):
        source = t.source_check()
        for w in (13, 14, 15):
            bc = u.bands(w)
            with u.parameters(w):
                for d in (22, 23, 24):
                    count = checks = sections = 0
                    least = None
                    for r in range((w + 3) // 4, w + 1):
                        for d0 in range(r, d + 1):
                            for part in c.parts(d0 - r):
                                L = u.mass(w, d, max(3 * d, 3 * d0 + 2 * r))
                                best = None
                                for B, Q, n in u.options(w, r, part):
                                    seq = t.schedule(B - (w - 9), Q, L, source)
                                    if seq and (best is None or len(seq) < len(best[0])):
                                        best = (seq, B, Q, n)
                                require(best is not None, ("upper moment", w, d, d0, r, part))
                                seq, B, Q, n = best
                                require(seq[-1][1] == 0, "upper complete descent")
                                bound = seq[0][1]
                                for price, end in seq[1:]:
                                    gap = (B - (w - 9) - N * Q * F(price, 10**7) - bound) // 1
                                    least = gap if least is None else min(least, gap)
                                    bound = end
                                count += 1
                                checks += n
                                sections = max(sections, len(seq))
                    bill = c.charge(d, w, sections * c.SPEC[2], sections * c.SPEC[1]) + 2 * d
                    require(
                        bill < REGULAR and sections * max(c.SPEC[1:3]) < D + 1 - 2600,
                        "upper charges",
                    )
                    row = dict(
                        w=w,
                        d=d,
                        q=list(range(1, 3 if w == 13 else 4)),
                        patterns=count,
                        states=checks,
                        sections=sections,
                        minimum=least,
                        charge=bill,
                        bands=bc,
                    )
                    out.append(row)
                    print("PASS upper", row, flush=True)
    return dict(hits=A, rows=out)


def signed_coefficient(A, d, w, q, r, part, mu, sp, co, exact=False):
    """A true coefficient-height comparison, with optional exact rank debits."""
    from scripts.probes.fourth_order_lists import graded_moments as c

    m, W, V, cc, H = sp
    source = (W, V, cc, ((3, 2, H),))
    mp = (W - w, V - d, cc - q, ((3, 2, H - mu),))
    Z, T, U = moments(*source, 101)
    Y, tt, uu = moments(*mp, 101)
    require(
        (Z, T, U) == moments(*source, 100003) and (Y, tt, uu) == moments(*mp, 100003),
        "coefficient moments",
    )
    R = rank(m, *source, 101)
    rr = rank(m, *mp, 101)
    z = rr - rank(m - 1, *mp, 101)
    require(
        R == rank(m, *source, 100003)
        and rr == rank(m, *mp, 100003)
        and z == rr - rank(m - 1, *mp, 100003),
        "coefficient rank specializations",
    )
    require(0 < z < Y and m * N + 5 < j.a.BUDGET and co[-1] == c.M, "coefficient source guards")
    require(4 * cc <= W <= V < D + 1 - 2600 and H >= 3 * V and m > d + w, "coefficient support")
    require(4 * (cc - q) <= W - w <= V - d and H - mu >= 3 * (V - d), "coefficient multiplier")
    require(W <= c.SPEC[1] and V <= c.SPEC[2], "charged coefficient caps")
    f = m * A * (Z - Y) - D * (T - tt) + U - uu + (d * D - w) * Y - N * (R - rr)
    bill, local = c.local_prices(r, part, -1, 0, tuple(co))
    costs = [z * g for g in range(d + w + 1)]
    if exact:
        costs = [rr - rank(m - g, *mp, 101) for g in range(d + w + 1)]
        require(
            costs == [rr - rank(m - g, *mp, 100003) for g in range(d + w + 1)],
            "exact coefficient debits",
        )
    intercept = max(0, max(ceil(F(c.M * costs[g], Y)) - v for g, v in local.items()))
    missing = d - r - sum(part)
    require(missing >= 0, "retained coefficient degree")
    bill += missing * D * c.M + N * intercept
    margin = (c.M * f - Y * bill) // (c.M * Y)
    require(margin > 0, ("signed coefficient", d, w, q, r, part, mu, margin))
    return dict(
        d=d,
        w=w,
        q=q,
        r=r,
        part=part,
        grade=mu,
        support=sp,
        prices=co,
        Z=Z,
        T=T,
        U=U,
        Y=Y,
        Tprime=tt,
        Uprime=uu,
        R=R,
        Rprime=rr,
        z=z,
        f=f,
        bill=bill,
        intercept=intercept,
        local=sorted(local.items()),
        margin=margin,
        states=len(c.states(r, part, -1, 0)),
        costs=costs,
        exact=exact,
    )


def boundary_moments(A, *, top=None):
    from scripts.probes.fourth_order_lists import initial_degree_bridge as b

    c = b.c
    t = b.t
    out = []
    with patch.object(b, "A", A), b.parameters():
        t.band_checks()
        source = t.source_check()
        prices = c.moment_bank(True)
        for d, g in BOUNDARY_GRADES.items():
            patterns = checks = sections = 0
            least = None
            exception = False
            new_signed = []
            for r in range(4, 13):
                for d0 in range(r, d + 1):
                    mu = max(3 * d, 3 * d0 + 2 * r)
                    if mu >= g:
                        continue
                    L = t.shifted_mass(d, mu)
                    for part in c.parts(d0 - r):
                        if d == 25 and r == 9 and part == (1,) * 16:
                            exception = True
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
                        if (
                            best is None
                            and (d == 25 or (d == 26 and top is not None))
                            and (r, part) == (9, (1,) * 15)
                        ):
                            for q in (1, 2):
                                for actual in range(mu, g):
                                    rec = signed_coefficient(
                                        A,
                                        d,
                                        12,
                                        q,
                                        r,
                                        part,
                                        actual,
                                        (100000, 78696, 137768, 15834, 485330),
                                        (35714285, 0, c.M),
                                    )
                                    new_signed.append(rec)
                            patterns += 1
                            sections = max(sections, 1)
                            print("PASS new boundary coefficient", d, r, len(part), flush=True)
                            continue
                        require(best is not None, ("boundary moment", d, d0, r, part))
                        seq, B, Q, n = best
                        require(seq[-1][1] == 0, "complete boundary descent")
                        bound = seq[0][1]
                        for pr, end in seq[1:]:
                            gap = (B - 3 - N * Q * F(pr, 10**7) - bound) // 1
                            least = gap if least is None else min(least, gap)
                            bound = end
                        patterns += 1
                        checks += n
                        sections = max(sections, len(seq))
            require(exception == (d == 25), "signed exception inventory")
            signed = None
            if d == 25 and top is not None:
                signed = [top(A, 12, q, mu) for q in (1, 2) for mu in (93, 94)]
            elif d == 25:
                signed = [
                    signed_coefficient(
                        A,
                        25,
                        12,
                        q,
                        9,
                        (1,) * 16,
                        mu,
                        (100000, 78696, 137768, 15834, 480000),
                        (32359678 if q == 1 else 32359676, 0, c.M),
                        exact=True,
                    )
                    for q in (1, 2)
                    for mu in (93, 94)
                ]
            bill = c.charge(d, 12, sections * c.SPEC[2], sections * c.SPEC[1]) + 2 * d
            if signed and top is not None:
                bill = max(bill, *(rec["charge"] for rec in signed))
            require(
                bill < REGULAR and sections * max(c.SPEC[1:3]) < D + 1 - 2600,
                "boundary moments charge",
            )
            row = dict(
                d=d,
                q=[1, 2],
                grade=g,
                patterns=patterns,
                states=checks,
                sections=sections,
                least=least,
                signed=signed,
                new_signed=new_signed,
                charge=bill,
            )
            out.append(row)
            print(
                "PASS boundary moments",
                {k: v for k, v in row.items() if k not in ("signed", "new_signed")},
                flush=True,
            )
    return dict(hits=A, rows=out)


def degree26(A):
    out = []
    d = 26
    w = 11
    for q in (1, 2):
        for grade in range(78, 101):
            W, V, c, b, H = 577460, 980545, 118635, 907750, 3450000
            caps = ((3, 2, H),)
            Z, _, _ = moments(W, V, c, caps, 101)
            Y, _, _ = moments(W - w, V - d, c - q, ((3, 2, H - grade),), 101)
            rho = 99 * Y // (100 * (Z - Y))
            row = checked(A, d, w, q, (W, V, c, caps), (b, rho), (grade,))
            bill = ceil(F(8, 3) * (D + 81) ** 3 * F(j.a.fc.phi288(d, w + 1, d, w, V, W), 288))
            require(bill < REGULAR, "degree26 section")
            row.update(q=q, degree=d, grade=grade, charge=bill)
            out.append(row)
            print("PASS degree26", q, grade, row["least_integer_marking"], flush=True)
    require(len(out) == 46, "degree26 grade coverage")
    return dict(hits=A, rows=out, endpoint=max(r["least_integer_marking"] for r in out))


def hard_cases(A):
    from scripts.probes.fourth_order_lists import graded_moments as c
    from scripts.probes.fourth_order_lists import graded_eleven as ge
    from scripts.probes.fourth_order_lists import twelve_weight_specific as t

    out = []
    with patch.dict(c.BANDS, ge.late.hh.BANDS), c.marking(A):
        c.states.cache_clear()
        for (r, part, sp, co), mu in zip(DEGREE25_PRICES, (87, 92, 96), strict=True):
            rec = signed_coefficient(A, 25, 11, 1, r, part, mu, sp, co, exact=True)
            require(
                c.states(r, part, -1, 0) == ge.joint_states(r, part, (), 0),
                "independent Newton-state reconstruction",
            )
            out.append(rec)
    with patch.multiple(t, A=A, G=A - D + 4), t.parameters():
        c.states.cache_clear()
        rec = signed_coefficient(
            A,
            25,
            12,
            2,
            9,
            (1,) * 16,
            94,
            (100000, 78696, 137768, 15834, 480000),
            (32359676, 0, c.M),
            exact=True,
        )
        out.append(rec)
    return dict(hits=A, rows=out)


def independent_squarefree(r, d, prices):
    """Rational-root valuations independently reproduce all used local price envelopes."""
    from scripts.probes.fourth_order_lists import fibre_moments as fm

    slopes = sorted({F(j, t) for t in range(1, d + 1) for j in range(t + 1)})
    bydegree = [{()}] + [set() for _ in range(d)]
    for slope in slopes:
        old = [ss.copy() for ss in bydegree]
        for used in range(d + 1):
            for size in range(slope.denominator, d - used + 1, slope.denominator):
                bydegree[used + size].update(vs + (slope,) * size for vs in old[used])
    loss = fm.signed.tr.BANDS[r] + (0,) * (2 * d + r + 1)
    envelopes = [{} for _ in prices]
    for vs in bydegree[d]:
        pair = 2 * sum((d - 1 - i) * v for i, v in enumerate(vs))
        require(pair.denominator == 1, "integral independent discriminant order")
        full = int(all(v > 0 for v in vs))
        faces = []
        for value in sorted({F(0)} | set(vs)):
            if value == 1:
                continue
            prefix = sum(v for v in vs if v <= value)
            tail = sum(v > value for v in vs)
            require(prefix.denominator == 1, "integral independent Newton vertex")
            faces.append((int(prefix), tail))
        for h in range(r + 1):
            g = min(r + h + u + t - loss[h + u] for u, t in faces)
            for co, env in zip(prices, envelopes, strict=True):
                key = g, full
                value = 10**9 * h + co * int(pair)
                env[key] = min(env.get(key, value), value)
    states = fm.states(r, (1,) * d)
    for co, env in zip(prices, envelopes, strict=True):
        expected = {}
        for g, h, cs in states:
            key = g, cs[1]
            value = 10**9 * h + co * cs[0]
            expected[key] = min(expected.get(key, value), value)

        # The inherited engine keeps the first content order on each
        # unchanged-loss run. Advancing content adds M*(1-x)>=0.
        # Restore that harmless linear continuation before comparing.
        def continuation(data):
            result = {}
            for flag in (0, 1):
                points = [(g, v) for (g, f), v in data.items() if f == flag]
                if not points:
                    continue
                for g in range(min(k for k, v in points), d + r + 1):
                    result[g, flag] = min(v + 10**9 * (g - k) for k, v in points if k <= g)
            return result

        require(
            continuation(env) == continuation(expected),
            ("independent squarefree price envelope", r, d, co),
        )
    rec = dict(
        length=r,
        roots=d,
        rational_partitions=len(bydegree[d]),
        states=len(states),
        envelopes=len(prices),
        priced_contacts=len(envelopes[0]),
    )
    print("PASS independent squarefree", rec, flush=True)
    return rec


def controls():
    j.a.fc.check_small()
    out = j.controls()
    out["squarefree"] = [
        independent_squarefree(8, 15, (35714285,)),
        independent_squarefree(6, 19, (25741478, 26837348)),
        independent_squarefree(9, 16, (32557366, 32359676)),
    ]
    return out


COMPONENTS = (
    "primary",
    "affine",
    "upper",
    "boundary",
    "boundary26edge",
    "boundary28",
    "boundary_moments",
    "early",
    "degree25",
    "degree26",
    "late27",
    "late28",
    "twelve",
    "low",
    "hard",
    "controls",
)


def dispatch(task):
    name, A = task
    j.memory_limit()
    functions = {
        "low": low_part,
        "boundary": boundary,
        "degree25": degree25,
        "primary": initial_primary,
        "affine": initial_affine,
        "upper": upper,
        "boundary_moments": boundary_moments,
        "boundary28": lambda A: boundary(A, ((28, 88, 3480000),)),
        "boundary26edge": lambda A: boundary(A, ((26, 92, 3450000, 92),)),
        "degree26": degree26,
        "late27": lambda A: j.part((27, A))[1],
        "late28": lambda A: j.part((28, A))[1],
        "early": lambda A: j.part(("early", A))[1],
        "twelve": lambda A: j.part(("twelve", A))[1],
        "hard": hard_cases,
        "controls": lambda A: controls(),
    }
    return name, functions[name](A)


def assemble(A, reports, *, revised=False):
    cuts = TOP_CUTS if revised else INITIAL_CUTS
    from scripts.probes.fourth_order_lists import graded_moments as c
    from scripts.probes.fourth_order_lists import combined_722349 as inherited

    universe = frozenset(c.TERMINAL)
    require(
        universe == frozenset(inherited.outer.old.ref.rs.TERMINAL) and len(universe) == 268,
        "independent residual inventories",
    )
    require(c.REMAINING == inherited.outer.old.ref.REMAINING == REGULAR, "regular reserve")
    require(inherited.outer.old.ref.rs.ap.A == 722000000 <= A, "residual marking")
    require(set(reports) == set(COMPONENTS), "all proof components present")
    assigned = {}
    sizes = {}

    def add(key, bill, section):
        require(key in universe and key not in assigned, ("disjoint coverage", key))
        require(type(bill) is int and 0 < bill < REGULAR, ("proper section charge", key, bill))
        assigned[key] = (bill, section)
        sizes[section] = sizes.get(section, 0) + 1

    prim = reports["primary"]
    require(prim["hits"] == A, "primary marking")
    require(
        [(r["w"], r["d"]) for r in prim["primary"]] == list(cuts.items()),
        "primary cut inventory",
    )
    for r in prim["primary"]:
        require(
            r["grade"] == 3 * r["d"] and r["margin"] > 0 and r["surplus"] > (A - D + 4) * r["mass"],
            "strict primary comparison",
        )
    for key in sorted(universe):
        _, w, d = key
        bills = [r["charge"] for r in prim["primary"] if w >= r["w"] and d >= r["d"]]
        if bills:
            add(key, min(bills), "primary")
    affine = reports["affine"]
    require(affine["hits"] == A, "affine marking")
    for r in affine["rows"]:
        require(r["surplus"] > 0 and r["least_integer_marking"] <= A, "affine comparison")
        add((r["q"], r["w"], r["d"]), r["charge"], "affine")
    upper = reports["upper"]
    require(upper["hits"] == A, "upper marking")
    require(
        [(r["w"], r["d"]) for r in upper["rows"]]
        == [(w, d) for w in (13, 14, 15) for d in (22, 23, 24)],
        "upper inventory",
    )
    for r in upper["rows"]:
        require(r["q"] == list(range(1, 3 if r["w"] == 13 else 4)), "upper last degrees")
        for q in r["q"]:
            add((q, r["w"], r["d"]), r["charge"], "upper")
    direct = []
    for name in ("boundary", "boundary26edge", "boundary28"):
        require(reports[name]["hits"] == A, "direct boundary marking")
        direct += reports[name]["rows"]
    moments = reports["boundary_moments"]
    require(moments["hits"] == A, "boundary moments marking")
    require([r["d"] for r in moments["rows"]] == list(BOUNDARY_GRADES), "boundary moment degrees")
    for mr in moments["rows"]:
        d = mr["d"]
        require(mr["q"] == [1, 2] and mr["grade"] == BOUNDARY_GRADES[d], "boundary partition")
        for q in (1, 2):
            rows = [r for r in direct if (r["degree"], r["q"]) == (d, q)]
            require(
                sorted(r["grade"] for r in rows) == list(range(BOUNDARY_GRADES[d], 3 * d + 25)),
                "all boundary grades",
            )
            require(
                all(r["surplus"] > 0 and r["least_integer_marking"] <= A for r in rows),
                "boundary strictness",
            )
            add((q, 12, d), max(mr["charge"], max(r["charge"] for r in rows)), "boundary12")
    require(len(direct) == 110, "complete direct boundary inventory")
    tail = universe - assigned.keys()
    require(
        len(tail) == 68 and {tuple(k) for k in affine["remaining"]} == tail, "same 68-case tail"
    )
    low = reports["low"]
    require(low["agreements"] == A and low["remaining_population"] == REGULAR, "low marking")
    bills = {(q, w, d): bill for q, w, d, bill in low["charges"]}
    require(len(bills) == 55 and len(bills.keys() & tail) == 48, "low inventory")
    for key in sorted(tail):
        if key[1] <= 10:
            add(key, bills[key], "low")
    early = reports["early"]["rows"]
    require([r["degree"] for r in early] == [22, 23, 24], "early degrees")
    for r in early:
        require(r["agreements"] == A and not r["failed"], "early comparisons")
        for q in (1, 2):
            add((q, 11, r["degree"]), r["charge"], "early")
    d25 = reports["degree25"]
    require(d25["hits"] == A and len(d25["rows"]) == 1, "coefficient marking")
    rec = d25["rows"][0]
    require(
        rec["degree"] == 25
        and not rec["failed"]
        and rec["agreements"] == A
        and rec["retained"] == 2219
        and rec["signed_comparisons"] == 408,
        "coefficient inventory",
    )
    for q in (1, 2):
        add((q, 11, 25), rec["charge"], "coefficient25")
    d26 = reports["degree26"]
    require(d26["hits"] == A, "degree26 marking")
    for q in (1, 2):
        rows = [r for r in d26["rows"] if r["q"] == q]
        require([r["grade"] for r in rows] == list(range(78, 101)), "degree26 actual grades")
        require(all(r["degree"] == 26 and r["surplus"] > 0 for r in rows), "degree26 comparisons")
        add((q, 11, 26), max(r["charge"] for r in rows), "weighted26")
    for d in (27, 28):
        late = reports["late" + str(d)]
        require(late["hits"] == A and late["required_population"] == REGULAR, "late marking")
        for q in (1, 2):
            rows = [r for r in late["rows"] if r["q"] == q]
            require([r["grade"] for r in rows] == list(range(d, d + 12)), "late grade coverage")
            require(
                all(r["surplus"] > 0 and r["excess_coefficient"] >= 0 for r in rows),
                "late strictness",
            )
            add((q, 11, d), max(r["charge"] for r in rows), "late")
    twelve = reports["twelve"]
    require(twelve["hits"] == 722000000 <= A, "inherited twelve marking")
    require({int(d) for d in twelve["population_bounds"]} == {22, 23, 24}, "twelve degrees")
    for d, bill in twelve["population_bounds"].items():
        for q in (1, 2):
            add((q, 12, int(d)), bill, "twelve")
    require(assigned.keys() == universe, "all terminal shapes")
    expected = dict(
        primary=143 if revised else 146,
        affine=25 if revised else 22,
        upper=24,
        boundary12=8,
        low=48,
        early=6,
        coefficient25=2,
        weighted26=2,
        late=4,
        twelve=6,
    )
    require(sizes == expected, "disjoint partition sizes")
    require(
        (A, N - A) == ((722236260, 351505564) if revised else (HITS, 351491824))
        and 6 * A >= N and 10 * (A - D - 1) >= N,
        "endpoint and geometry",
    )
    summary = dict(
        agreements=A,
        safe_errors=N - A,
        first_failure_at_least=N - A + 1,
        gain_over_joint_boundary=N - A - 351458824,
        inventory=len(universe),
        partition=sizes,
        regular_population=REGULAR,
        largest_bound=max(b for b, _ in assigned.values()),
        largest_tail_bound=max(assigned[k][0] for k in tail),
        status="Written geometry with exact replay and local Lean certificates; no operational Lean LIST or MCA theorem",
    )
    print("VERIFIED complete retained-boundary LIST comparison", summary, flush=True)
    return dict(
        summary=summary, bounds=[[*k, *assigned[k]] for k in sorted(assigned)], checks=reports
    )


def json_default(x):
    if isinstance(x, F):
        return dict(numerator=x.numerator, denominator=x.denominator)
    raise TypeError(type(x))


def main():
    parser = argparse.ArgumentParser(description=__doc__, allow_abbrev=False)
    parser.add_argument("--component", choices=COMPONENTS)
    parser.add_argument("--hits", type=int, default=HITS)
    parser.add_argument("--jobs", type=int, choices=(1, 2, 3, 4), default=1)
    parser.add_argument("--assemble-dir", type=Path)
    parser.add_argument("--report", type=Path, required=True)
    args = parser.parse_args()
    j.memory_limit()
    require(722000000 <= args.hits <= 722283000, "marking range")
    require(not (args.component and args.assemble_dir), "component or assembly")
    if args.component:
        result = dispatch((args.component, args.hits))[1]
    elif args.assemble_dir:
        reports = {
            name: json.loads((args.assemble_dir / (name + ".json")).read_text())
            for name in COMPONENTS
        }
        result = assemble(args.hits, reports)
    else:
        with get_context("spawn").Pool(args.jobs, maxtasksperchild=1) as pool:
            reports = dict(
                pool.imap_unordered(
                    dispatch, ((name, args.hits) for name in COMPONENTS), chunksize=1
                )
            )
        result = assemble(args.hits, reports)
    args.report.write_text(json.dumps(result, indent=2, default=json_default) + "\n")


if __name__ == "__main__":
    main()
