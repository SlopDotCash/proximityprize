"""Replay the 68-case proof at fewer hits, with explicit checks.

Run from repository root: python3 -B -m scripts.probes.fourth_order_lists.combined_722349
Uses the in-tree exact polytope/local-price engines; no external packages.
See combined-722349.md for the written geometric dependencies.
"""

import argparse
import io
from contextlib import redirect_stdout
import json
from collections import Counter
from fractions import Fraction as F
from math import ceil, lcm
from pathlib import Path
from unittest.mock import patch

if __package__:
    from . import (
        affine_722350 as af,
        combined_722350 as combined,
        degree_26_half as d26,
        early_eleven,
        early_twelve,
        late_eleven as le,
        outer_722350 as outer,
    )
else:
    import affine_722350 as af
    import combined_722350 as combined
    import degree_26_half as d26
    import early_eleven
    import early_twelve
    import late_eleven as le
    import outer_722350 as outer
N, D = 2**30, 2**29 - 1
A = 722349000
G = A - D + 4
nr, ep, signed = d26.nr, d26.ep, d26.signed
SPEC28 = (26000000, 19248400, 34971700, 3600500, 122377500)
REPORT = {}


def require(ok, message):
    if not ok:
        raise ArithmeticError(message)


def primary(w, d, grade, spec, a=1, b=3, extra=F(0), hits=None, degree_cut=False):
    hits = A if hits is None else hits
    gamma = hits - D + 4
    m, W, v, c, H = spec
    require(a * D <= b * (gamma + extra), "height slope")
    require(4 * c <= W <= v < D + 1 - 2600 and H >= 3 * v, "source caps")
    require(m * N + 5 < le.pr.B, "cofactor witness budget")
    S = le.base.prior.surplus(spec, hits)
    scope = (
        {(ww, dd) for _, ww, dd in outer.old.ref.rs.TERMINAL if ww >= w and dd >= d}
        if degree_cut
        else {(w, d)}
    )
    require(bool(scope), "nonempty cofactor scope")
    charge = max(ceil(ep.GRAPH * ep.phi(max(dd, ww + 1), ww, v, W)) for ww, dd in scope)
    require(charge < le.pr.REMAINING, "cofactor population cap")
    y, i, j, s, r, shift_index = (ep.hl.LinearForm(e + (0,)) for e in ep.hl.I)
    x = i + j + s + r
    t = y + x
    box = [(0, v), (0, W), (0, W), (0, W), (0, c), (1, min(v // d, W // w, c))]
    cuts = [
        t + d * shift_index - v,
        i + 2 * j + 3 * s + 4 * r + w * shift_index - W,
        r + shift_index - c,
        3 * t + 2 * x + grade * shift_index - H,
        b * t + (d * b + a) * shift_index - b * (m * hits + W + gamma) // D,
    ]
    M = ep.hl.count(box, cuts, 101)
    require(M == ep.hl.count(box, cuts, 100003) > 0, "mass specializations")
    margin = (S + M - 1) // M - gamma
    require(margin > 0, ("primary comparison", w, d, grade, margin))
    print("primary", w, d, grade, a, b, "S,M,margin", S, M, margin, flush=True)
    REPORT.setdefault("primary", []).append(
        [w, d, grade, list(spec), a, b, hits, S, M, margin, charge]
    )
    return margin


def source():
    Z, S, J, K, ell = nr.setup(nr.SPEC)
    return Z, S + nr.m * (A - nr.A) * Z, J, K, ell


def intervals(d, w, grade, L):
    Z, S, J, K, ell = source()
    U = max(1, G - S // L + 10000)

    def shifted(v):
        return (
            S + (int(N * ell * v) - A) * Z - N * (J * ell**2 * v / 2 + F(K * ell, 12))
        )

    lo, hi = 0, 1000000
    while lo < hi:
        mid = (lo + hi) // 2
        if (shifted(F(mid, 10**9)) - G * L) // (nr.m * Z) < 100:
            lo = mid + 1
        else:
            hi = mid
    V = F(lo, 10**9)
    floors = ((S - (G - U) * L) // (nr.m * Z), (shifted(V) - G * L) // (nr.m * Z))
    require(0 < U < G and 0 < V < F(1, 144) and min(floors) > 0, "two-range floors")
    print("two ranges", d, w, grade, "U,V,mass,floors", U, V, L, floors, flush=True)
    REPORT.setdefault("ranges", []).append(
        [d, w, grade, U, V.numerator, V.denominator, L, list(floors)]
    )
    return U, V


def weights_eight_ten():
    e, a, s = af.e, af.a, af.s
    u, er, nw = e.u, e.er, e.nw
    MAXIMUM = af.MAXIMUM
    schedules = {}
    CUTOFF = 0

    def check_signed():
        old, nr = (s.old, s.nr)
        compare, moment, schedule = (old.comparisons, old.moments, nr.schedule)
        checked = []

        def upgraded(un, prices):
            for q in (1, 2):
                key = (10, 25, q, 8, (1,) * 8 + (2,) * 4)
                row = prices[*key, 94]
                require(
                    all((prices[*key, mu] == row for mu in range(88, 95))),
                    "arithmetic or coverage condition",
                )
                require(
                    row[0] == [50000, 42013, 67994, 8482]
                    and row[1] == 1
                    and (len(row[2]) == 2),
                    "arithmetic or coverage condition",
                )
                prices[*key, 95] = row
            compare(un, prices)

        def repriced(source, prices, un):
            prices[4, (4,) * 5] = [9577101852, -23709570000, 31000000000, 448490000, 0]
            moment(source, prices, un)

        def track(*args):
            seq = schedule(*args)
            checked.append((min((step[3] for step in seq)), len(seq)))
            return seq

        with (
            patch.multiple(old, comparisons=upgraded, moments=repriced),
            patch.object(nr, "schedule", track),
        ):
            require(s.verify(A) == MAXIMUM, "arithmetic or coverage condition")
        require(
            len(checked) == 1208 and min(checked)[0] > 0,
            "arithmetic or coverage condition",
        )
        require(max((n for _, n in checked)) <= 19, "arithmetic or coverage condition")

    def revised_intervals(d, curves):
        m, W, v, c, C = er.sp
        with u.wc.parameters(A):
            u.wc.support(er.sp)
            Z, _, S = u.wc.p.source(er.sp)
        L = ep.mass(er.sp, 1, d, 8, 1)[2]
        X = 82726
        require(
            C >= 3 * v + 2 * X
            and v + 3 * ((C - 3 * v) // 2) - 4 * X > m * (2 - F(A, N)),
            "weight-eight curvature",
        )
        _, i, j, aa, r, _ = (ep.hl.LinearForm(z + (0,)) for z in ep.hl.I)
        box = [(0, 0), (0, W), (0, W), (0, W), (0, c), (0, 0)]
        P = ep.hl.count(box, [u.wc.weight - W])
        U0 = ep.hl.count(box, [u.wc.weight - W, i + j + aa + r - X])
        J = F(9 * P - 2 * U0, 7)
        K = 3 * P - 2 * U0
        scale = round(Z / J)
        require(scale <= m, "weight-eight scale")
        bound = G - S // L + 10000
        require(0 < bound < G, "initial weight-eight deficit")
        rows = [(bound, 0)]
        for step in range(60):
            if bound == 0:
                break
            price = min(
                60000,
                min(
                    ((bb - bound - 10000) * 10**7 * u.M) // (z * N)
                    for bb, z in curves
                    if z > 0
                ),
            )
            require(price > 0, "weight-eight price")
            V = F(price, 10**7)
            T = (
                S
                + (int(N * scale * V) - A) * Z
                - N * (J * scale**2 * V / 2 + F(K * scale, 12))
            )
            nextbound = max(0, G - T // L + 10000)
            require(nextbound < bound, "weight-eight contraction")
            require(
                min(bb - z * N * V / u.M for bb, z in curves) > bound,
                "all weight-eight curves",
            )
            require(T > (G - nextbound) * L, "weight-eight interpolation")
            rows.append((nextbound, price))
            bound = nextbound
        require(bound == 0, "bounded weight-eight termination")
        schedules[d] = tuple(rows)
        with patch.object(u, "SCHEDULES", schedules):
            original_intervals(d, curves)
        print("weight-eight schedule", d, rows, flush=True)

    original_intervals = u.intervals
    # Exact degree-22 cutoff, before the Newton comparisons.
    m, W, v, c, j, price = e.AFFINE[22]
    p, q, z, y, constant = u.supports(22, (m, W, v, c))
    L = m + price * j
    left = (A * L - price * (22 * D - 8 + G)) * z + constant + (22 * D - 8) * y
    worst = max(
        N * (er.rank(L - price * g, p) - er.rank(L - price * g - g, q))
        for g in range(31)
    )
    CUTOFF = (worst - left) // (y - price * z) + 1
    require(CUTOFF >= 285294329, "degree-22 cutoff direction")
    print("degree-22 cutoff", CUTOFF, flush=True)
    er.hp.bands()
    counter = er.prior.prior.sh.prices.cached_counter()
    num, den = (F(A, N) ** 2).as_integer_ratio()
    nw.polygons.cache_clear()
    er.ceilings.cache_clear()
    with (
        patch.multiple(nw, SCALE=lcm(*range(1, 20)), LO=A, HI=A, GAP=0, Q=num, DEN=den),
        patch.multiple(
            u, A=A, GAMMA=G, SCHEDULES=af.SCHEDULES, intervals=revised_intervals
        ),
        patch.dict(e.AFFINE, {36: (*u.COMMON, 27, 1991)}),
        patch.object(u.wc.h.tc, "count", counter),
        patch.object(er.prior.prior.sh.triangular_profiles, "count", counter),
        patch.multiple(af, A=A, GAMMA=G, CUTOFF=CUTOFF),
    ):
        e.affine(22, A=A, cutoff=CUTOFF)
        require(CUTOFF == 454908123, "affine cutoff")
        for idx, row in enumerate(u.DIRECT):
            if idx == 2:
                af.graded_direct(row)
            else:
                e.direct(row, A, CUTOFF)
        require(
            min(e.affine(23, g, A=A) for g in range(46, 55)) > 0, "graded affine rows"
        )
        require(min(e.affine(d, A=A) for d in range(24, 36)) > 0, "affine rows")
        require(e.affine(36, A=A) > 0, "degree 36")
        u.weighted()
        for key in list(a.TABLE):
            q, w, d = key
            board, pair = (
                ((141150, 117000, 188700, 24700), (20, 1964 - 2 * q))
                if (w, d) == (10, 26)
                else (u.COMMON, a.TABLE[key])
            )
            with patch.object(u, "COMMON", board), patch.dict(a.TABLE, {key: pair}):
                require(a.affine(*key, hits=A) > 0, ("affine", key))
        for key, (j, rho, _) in outer.ADDED.items():
            with patch.dict(a.TABLE, {key: (j, rho)}):
                require(a.affine(*key, hits=A) > 0, ("added affine", key))
        check_signed()
    nw.polygons.cache_clear()
    er.ceilings.cache_clear()
    REPORT["weight_eight_schedules"] = {str(d): rows for d, rows in schedules.items()}
    REPORT["weight_eight_cutoff"] = CUTOFF
    return {d: e.cost(d, schedules) for d in (21, 22)}


def degree26():
    DATA = d26.DATA
    enumerate_cases = d26.enumerate_cases
    exceptions_set = d26.exceptions_set
    e = d26.e

    def verify_signed():
        full = enumerate_cases()
        records = json.loads(DATA.read_text())
        M = 10**9
        require(M == signed.M, "arithmetic or coverage condition")
        vals = []
        extra = []
        counts = Counter()
        for r, p, row in records:
            sp, j, vec = row
            p = tuple(p)
            full.remove((r, p))
            t = r + sum(p)
            require(t <= 26, "arithmetic or coverage condition")
            low = max(78, 3 * t + 2 * r)
            require(low <= 97, "arithmetic or coverage condition")
            for q in (1, 2):
                for mu in range(low, 98):
                    if max((co[-1] for co in vec)) <= M:
                        floors = list(signed.signed(26, 11, q, r, p, mu, row))
                        require(min(floors) > 0, (r, p, q, mu, floors))
                        vals.extend(floors)
                        counts[r] += len(floors)
                        continue
                    require(
                        low == 96
                        and t == 26
                        and (j == -1)
                        and (r == 9)
                        and (p in ((1,) * 17, (1,) * 15 + (2,))),
                        "arithmetic or coverage condition",
                    )
                    require(
                        sp == [100000, 84026, 135988, 16964, 480000] and len(vec) == 1,
                        "arithmetic or coverage condition",
                    )
                    F0, Y, z = signed.profile(26, 11, q, tuple(sp), mu)
                    co = tuple(vec[0])
                    H = co[-1]
                    require(
                        0 < z < Y and M * z <= H * Y and (H > M),
                        "arithmetic or coverage condition",
                    )
                    bill, best = signed.local_prices(r, p, -1, False, co)
                    b = max(
                        0, max((-(-M * z * g // Y) - cost for g, cost in best.items()))
                    )
                    gap = (
                        3 * M * F0 - Y * (3 * bill + 3 * N * b + (H - M) * 5 * D)
                    ) // (3 * M * Y)
                    print("height priced", len(p), q, mu, b, gap, flush=True)
                    require(gap > 0, "arithmetic or coverage condition")
                    extra.append(gap)
        require(
            not full and len(extra) == 8 and (min(extra) > 0),
            "arithmetic or coverage condition",
        )
        require(
            len(records) == 57 and len(vals) == 578 and (min(vals) > 0),
            "arithmetic or coverage condition",
        )
        print(
            "ordinary signed",
            len(records) - 2,
            len(vals),
            min(vals),
            counts,
            flush=True,
        )
        print("height priced", len(extra), min(extra), flush=True)

    def check(U, V, stronger):
        _, _, prices = e.certificates()
        bank = {
            (r, tuple(p)): co
            for r, p, co in json.loads(
                Path(signed.__file__).with_suffix(".json").read_text()
            )["moment"]
        }
        bank.update(prices)
        exceptions = exceptions_set()
        seen = set()
        nstates = nrows = used = 0
        mingap = 10**10
        for d0 in reversed(range(22, 27)):
            gap = 10**10
            for r in reversed(range(3, min(11, (97 - 3 * d0) // 2) + 1)):
                for p in nr.parts(d0 - r):
                    if (r, p) in exceptions:
                        seen.add((r, p))
                        continue
                    ss = nr.data(r, p)
                    co = bank.get((r, p))
                    B, Q, k = nr.row(r, p, co or nr.default(p, ss), ss)
                    margin = (B - 2 - Q * N * V - U) // 1
                    if (r, p) == (10, (1,) * 14):
                        require(
                            3 * d0 + 2 * r == 92, "arithmetic or coverage condition"
                        )
                        margin = (B - 2 - Q * N * stronger[1] - stronger[0]) // 1
                        print("degree 24 grade 92 row", margin, flush=True)
                    require(margin > 0, (d0, r, p, margin))
                    gap = min(gap, margin)
                    nstates += k
                    used += int(bool(co))
                    nrows += 1
            mingap = min(mingap, gap)
            print(
                "retained",
                d0,
                "min",
                gap,
                "cumulative",
                nrows,
                nstates,
                used,
                len(seen),
                flush=True,
            )
        require(seen == exceptions, "arithmetic or coverage condition")
        print(
            "moment rows, states, min, signed patterns",
            nrows,
            nstates,
            mingap,
            len(seen),
            flush=True,
        )
        require(
            (nrows, nstates, len(seen)) == (1698, 871635, 53) and mingap > 0,
            "arithmetic or coverage condition",
        )

    primary(11, 26, 98, d26.SPEC)
    primary(11, 26, 96, d26.SPEC, 2, 1, F(5 * D, 3))
    choices = {mu: intervals(26, 11, mu, d26.mass(nr.SPEC, mu)) for mu in (78, 92)}
    for f in (signed.local_prices, signed.profile, signed.states):
        f.cache_clear()
    with (
        patch.multiple(signed, A=A, G=G),
        patch.object(signed.tr, "BANDS", d26.hh.BANDS),
        patch.multiple(nr, A=A, G=G, alpha=F(A, N), BANDS=d26.hh.BANDS),
    ):
        verify_signed()
        check(*choices[78], choices[92])
    for f in (signed.local_prices, signed.profile, signed.states):
        f.cache_clear()


def late():
    data = json.loads(Path(le.__file__).with_suffix(".json").read_text())
    for d in (27, 28):
        hits = le.PARAM[27][0] if d == 27 else A
        gamma = hits - D + 4
        cap = le.PARAM[d][1]
        rows = le.load_rows(data[str(d)])
        cases = le.split(d, cap, rows)
        if d == 27:
            le.primary(d, hits, gamma)
            le.intervals(d)
            U, V = le.PARAM[d][2:4]
        else:
            primary(11, 28, 93, SPEC28, 19, 55)
            U, V = intervals(28, 11, 84, ep.mass(nr.SPEC, 1, 28, 11, 1)[2])
        for f in (signed.local_prices, signed.profile, signed.states):
            f.cache_clear()
        with (
            patch.multiple(signed, A=hits, G=gamma),
            patch.object(signed.tr, "BANDS", le.hh.BANDS),
            patch.multiple(nr, A=hits, G=gamma, alpha=F(hits, N), BANDS=le.hh.BANDS),
            patch.dict(le.PARAM, {d: (hits, cap, U, V, *le.PARAM[d][4:])}),
        ):
            floors = []
            for (r, p), row in rows.items():
                low = max(3 * d, 3 * (r + sum(p)) + 2 * r)
                require(low <= cap and r + sum(p) <= d, "signed grade coverage")
                for q in (1, 2):
                    for mu in range(low, cap + 1):
                        vals = (
                            le.reserve(d, q, r, p, mu)
                            if row is None
                            else list(signed.signed(d, 11, q, r, p, mu, row))
                        )
                        require(min(vals) > 0, ("signed late row", d, q, r, p, mu))
                        floors.extend(vals)
            require(len(floors) == (520 if d == 27 else 152), "late signed coverage")
            print("late signed", d, len(floors), min(floors), flush=True)
            le.moments(d, cases, data)
        for f in (signed.local_prices, signed.profile, signed.states):
            f.cache_clear()


def twelve():
    primary(12, 24, 81, outer.old.base.DEGREE[12][0])
    L = ep.mass(nr.SPEC, 1, 24, 12, 1)[2]
    U, V = intervals(24, 12, 72, L)
    data = json.loads(Path(outer.h.signed.__file__).with_suffix(".json").read_text())
    prices = {(r, tuple(p)): co for r, p, co in data["moment"]}
    skip, _, extra = outer.h.certificates()
    prices.update(extra)
    pairs = {
        (d, r)
        for d in range(22, 25)
        for r in range(13)
        if 3 * r + 2 >= 12 and 3 * d + 2 * r <= 80
    }
    require(
        pairs == {(22, 4), (22, 5), (22, 6), (22, 7), (23, 4), (23, 5), (24, 4)},
        "weight-twelve pairs",
    )
    count = states = 0
    minimum = 10**12
    with patch.multiple(nr, A=A, G=G, alpha=F(A, N), BANDS=le.hh.BANDS):
        for d0, r in sorted(pairs):
            for p in nr.parts(d0 - r):
                require((r, p) not in skip, ("unexpected retained exception", r, p))
                local = nr.data(r, p)
                B, Q, k = nr.row(
                    r, p, prices.get((r, p)) or nr.default(p, local), local
                )
                gap = (B - 3 - N * Q * V - U) // 1
                require(gap > 0, ("weight-twelve moment", r, p))
                minimum = min(minimum, gap)
                count += 1
                states += k
    require((count, states) == (296, 123995), "weight-twelve coverage")
    print("twelve moments", count, states, minimum, flush=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__, allow_abbrev=False)
    parser.add_argument(
        "--part",
        choices=("primary", "eight-ten", "26", "late", "12", "all"),
        default="all",
    )
    parser.add_argument("--report", help="write exact output certificate JSON")
    args = parser.parse_args()
    require(__debug__, "Imported baseline verifiers require assertions enabled")
    require(A == 722349000, "this certificate fixes a single marking")
    require(6 * A >= N and 10 * (A - D - 1) >= N, "geometric marking hypotheses")
    le.hh.bands(11)
    le.hh.bands(12)
    require(
        early_eleven.A <= A and early_twelve.A <= A and le.PARAM[27][0] <= A,
        "marking availability",
    )
    require(
        outer.old.ref.rs.ap.A == 722000000 and len(outer.old.ref.rs.TERMINAL) == 268,
        "residual census",
    )
    counter = signed.dp.cached_counter()
    with patch.object(ep.hl, "count", counter):
        if args.part in ("all", "primary"):
            for w, (d, _) in outer.LIMITS.items():
                primary(w, d, 3 * d, outer.old.base.DEGREE[w][0], degree_cut=True)
        if args.part in ("all", "eight-ten"):
            eight_charges = weights_eight_ten()
        if args.part in ("all", "26"):
            degree26()
        if args.part in ("all", "late"):
            late()
        if args.part in ("all", "12"):
            twelve()
        if args.part == "all":
            early_eleven.verify(True)
            early_twelve.verify(True)
            with redirect_stdout(io.StringIO()):
                cover = combined.verify(False)
            baseline_keys = frozenset(cover)
            for d, charge in eight_charges.items():
                cover[1, 8, d] = charge
            for q in (1, 2):
                cover[q, 11, 28] = ceil(ep.GRAPH * ep.phi(28, 11, SPEC28[2], SPEC28[1]))
            require(
                len(cover) == 68 and max(cover.values()) < outer.old.ref.REMAINING,
                "68-case population",
            )
            REPORT["agreements"] = A
            REPORT["first_failure_floor"] = N - A + 1
            REPORT["maximum_charge"] = max(cover.values())
            REPORT["charges"] = [[*key, value] for key, value in sorted(cover.items())]
            require(
                cover[1, 11, 28]
                == max(cover.values())
                == 58371222312133416806634654957253427200,
                "peak charge",
            )
            REPORT["remaining_population"] = outer.old.ref.REMAINING
            require(
                frozenset(cover) == baseline_keys, "unchanged exhaustive 68 triples"
            )
            print(
                "VERIFIED WRITTEN FIRST-FAILURE FLOOR",
                N - A + 1,
                "maximum charge",
                max(cover.values()),
                flush=True,
            )
    if args.report:
        Path(args.report).write_text(json.dumps(REPORT, indent=2) + "\n")


if __name__ == "__main__":
    main()
