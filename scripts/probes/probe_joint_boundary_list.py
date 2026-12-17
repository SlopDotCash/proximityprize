"""Actual-grade height cuts and joint contact prices for half-rate LIST.

Exact replay of a written geometric proof, not an operational Lean endpoint.
Uses the published cone/Newton engines and the independent Newton control.
See docs/research/proximity-gap/joint-boundary-list.md. Run without -O.
"""

import argparse
import json
from fractions import Fraction as F
from functools import cache
from itertools import product
from math import ceil, comb, prod
from multiprocessing import get_context
from pathlib import Path
from types import SimpleNamespace
from unittest.mock import patch

# The child workers also import these modules by their full package names.
if not __package__:
    import sys
    sys.path.insert(0, str(Path(__file__).resolve().parents[2]))

from scripts.probes.fourth_order_lists import affine_degree_schedule as a
from scripts.probes.fourth_order_lists import marked_contact_half as previous
from scripts.probes.fourth_order_lists.worker_limit import cap_address_space

HITS = 722283000
N, D, REGULAR = a.N, a.D, a.REMAINING
PIECES = (25, "low", "early", 26, 27, 28, "initial", "twelve")
require = a.require
RESERVED = (265500, 232685, 359907, 48856, 796875)
CUTOFF_SUPPORT = (250000, 215150, 336525, 45155, 17, 4175)
LOW23 = (185266, 125067, 193309, 27377, 423800, 2375)
MOMENT_SOURCE = (384000, 284211, 515244, 52684, 1803939)


def memory_limit():
    cap_address_space(4)
    require(__debug__, "Inherited checks require enabled assertions; do not use -O")


@cache
def moments(W, V, c, caps, k):
    box = [(0, V), (0, W), (0, W), (0, W), (0, c), (1, max(V, W, 1))]
    cuts = [a.t - V, a.p - W] + [al * a.t + be * a.x - h for al, be, h in caps]
    return tuple(a.fc.count(box, cuts + [a.ell - y], k) for y in (1, a.t, a.p))


@cache
def rank(b, W, V, c, caps, k):
    return a.fc.rank(b, W, V, c, caps, k)[2]


def comparison(A, d, w, q, source, orders, grades, k=101):
    W, V, c, caps = source
    b, rho = orders
    mp = (
        W - w,
        V - d,
        c - q,
        tuple((al, be, h - g) for (al, be, h), g in zip(caps, grades, strict=True)),
    )
    require(4 * c <= W <= V < D + 1 - 2600 and 4 * (c - q) <= W - w <= V - d, "support guards")
    require(all(al >= 0 and be > 0 and h >= al * V for al, be, h in caps), "source cuts")
    require(all(h >= al * (V - d) for al, be, h in mp[3]), "multiplier cuts")
    require(
        b > (rho + 1) * (d + w) and rho >= 0 and b * N + 5 < a.BUDGET, "orders and characteristic"
    )
    Z, T, U = moments(*source, k)
    Y, t, u = moments(*mp, k)
    z = Z - Y
    require(z > 0 and Y > 0, "positive quotient")
    costs = [
        rank(b - rho * g, *source, k) - rank(b - (rho + 1) * g, *mp, k) for g in range(d + w + 1)
    ]
    budget = d * D - w + A - D + 4
    left = (A * b - rho * budget) * z - D * (T - t) + U - u + (d * D - w) * Y
    return dict(
        Z=Z,
        T=T,
        U=U,
        Y=Y,
        Tprime=t,
        Uprime=u,
        z=z,
        costs=costs,
        left=left,
        denominator=(b - rho) * z,
        excess_coefficient=Y - rho * z,
        order=b,
        rho=rho,
        source=[W, V, c, caps],
        grades=list(grades),
        d=d,
        w=w,
        q=q,
    )


def priced(A, row, exhaustive=False):
    costs = row["costs"]
    d, w = row["d"], row["w"]
    s = row["rho"] * row["z"]
    Y = row["Y"]
    prices = {F(-s), F(Y - s)}
    if s <= Y:
        prices.add(F(0))
    hull = previous.upper_hull(costs)
    pairs = (
        (
            ((i, costs[i]), (j, costs[j]))
            for i in range(len(costs))
            for j in range(i + 1, len(costs))
        )
        if exhaustive
        else zip(hull, hull[1:])
    )
    for (i, x), (j, y) in pairs:
        p = F(y - x, j - i)
        if -s <= p <= Y - s:
            prices.add(p)
    budget = d * D - w + A - D + 4
    M = max(costs)
    candidates = []
    for p in prices:
        num, den = p.as_integer_ratio()
        mt = max(den * v - num * g for g, v in enumerate(costs))
        margin = den * row["left"] - (N - A) * den * M - A * mt - num * budget
        slope = den * row["denominator"] + den * M - mt - num
        require(slope > 0, "positive marking slope")
        endpoint = A - margin // slope + (margin % slope == 0)
        candidates.append((endpoint, p, margin, slope, mt))
    endpoint, p, margin, slope, mt = min(candidates)
    num, den = p.as_integer_ratio()
    require(0 <= den * s + num <= den * Y, "joint price and unrestricted height excess")
    return dict(
        price_num=num,
        price_den=den,
        maximum=M,
        tilted=mt,
        surplus=margin,
        denominator=slope,
        excess_coefficient=den * (Y - s) - num,
        least_integer_marking=endpoint,
        active_contacts=[g for g, v in enumerate(costs) if den * v - num * g == mt],
    )


def checked(A, d, w, q, source, orders, grades):
    row = comparison(A, d, w, q, source, orders, grades)
    require(
        row == comparison(A, d, w, q, source, orders, grades, 100003),
        "two exact cone specializations",
    )
    result = priced(A, row)
    require(result == priced(A, row, True), "upper hull versus all pair slopes")
    require(
        result["surplus"] > 0,
        ("strict comparison", d, w, q, grades, result["least_integer_marking"]),
    )
    result["raw"] = row
    return result


def reserved(low, cutoff):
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
    for mu in (50, 51, 52):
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
        actual_cutoff = (N * max(cr["costs"]) - cr["left"]) // cr["excess_coefficient"] + 1
        local_cutoff = min(cutoff, max(0, actual_cutoff))
        low.REPORT.setdefault("graded_cutoffs", []).append(
            dict(grade=mu, cutoff=actual_cutoff, raw=cr)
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


def low_part(A):
    from scripts.probes.fourth_order_lists import fibre_low_weight as low

    e = low.af.e
    old_affine = e.affine
    old_cost = e.cost
    old_schedule = low.cd.schedule

    def schedule(src, curves, mass, hits, order, **kwargs):
        seq = old_schedule(src, curves, mass, hits, order, **kwargs)
        if not seq:
            return seq
        Z, S, J, K, ell = src
        gap = hits - D + 4
        require(seq[0][0] == 0 and seq[0][2] is None, "initial moment row")
        bound = seq[0][1]
        require(S > (gap - bound) * mass, "independent initial moment inequality")
        for price, nextbound, _, _ in seq[1:]:
            V = F(price, 10**7)
            require(0 < V <= F(1, 144) and 0 <= nextbound < bound, "moment descent")
            require(all(B - N * Q * V > bound for B, Q in curves), "independent curve overlap")
            T = S + (int(N * ell * V) - hits) * Z - N * (J * ell**2 * V / 2 + F(K * ell, 12))
            require(T > (gap - nextbound) * mass, "independent moment interpolation")
            bound = nextbound
        require(bound == 0, "complete moment descent")
        low.REPORT.setdefault("curvature_schedules", []).append(
            dict(source=src, curves=curves, mass=mass, hits=hits, order=order, rows=seq)
        )
        return seq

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
        if d != 23 or grade != 54:
            return old_affine(d, grade, **kwargs)
        r = checked(kwargs["A"], 23, 8, 1, (W, V, c, ((2, 1, H),)), (b, rho), (grade,))
        low.REPORT["joint_affine23"] = r
        print("PASS new affine23", r["least_integer_marking"], flush=True)
        return max(1, r["surplus"] // r["denominator"])

    def cost(d, schedules=e.SCHEDULES):
        old = old_cost(d, schedules)
        return max(old, e.er.prior.charge(23, 8, V, W)) if d == 23 else old

    with (
        patch.dict(e.AFFINE, {22: CUTOFF_SUPPORT}),
        patch.object(e, "affine", affine),
        patch.object(e, "cost", cost),
        patch.object(low, "graded_reserved", lambda cutoff: reserved(low, cutoff)),
        patch.object(low, "SOURCEM", MOMENT_SOURCE),
        patch.object(low.cd, "schedule", schedule),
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


def part(task):
    name, A = task
    memory_limit()
    if name == 25:
        from scripts.probes.fourth_order_lists import degree25_weighted

        return name, degree25_weighted.verify()
    if name == "low":
        return name, low_part(A)
    from scripts.probes.fourth_order_lists import combined_722298 as inherited

    with patch.object(inherited, "HITS", A):
        return name, inherited.part(name)


def combine(A, results):
    from scripts.probes.fourth_order_lists import graded_moments as kernel
    from scripts.probes.fourth_order_lists import combined_722349 as prior

    universe = frozenset(prior.outer.old.ref.rs.TERMINAL)
    require(len(universe) == 268 and universe == kernel.TERMINAL, "independent inventories")
    require(kernel.REMAINING == prior.outer.old.ref.REMAINING == REGULAR, "inherited reserve")
    require(prior.outer.old.ref.rs.ap.A == 722000000 <= A, "original active marking")
    assigned = {}
    sizes = {}

    def add(key, bill, source):
        require(key in universe and key not in assigned, ("partition", key))
        require(type(bill) is int and 0 < bill < REGULAR, ("population", key, bill))
        assigned[key] = (bill, source)
        sizes[source] = sizes.get(source, 0) + 1

    initial = results["initial"]
    cuts = initial["primary"]
    require(initial["hits"] == 722283000 <= A, "initial marking")
    require(
        [(r["w"], r["d"]) for r in cuts]
        == [(8, 40), (9, 37), (10, 35), (11, 31), (12, 28), (13, 23)],
        "degree cuts",
    )
    for key in sorted(universe):
        _, w, d = key
        eligible = [r["charge"] for r in cuts if w >= r["w"] and d >= r["d"]]
        if eligible:
            add(key, min(eligible), "primary")
    for row in initial["affine"]:
        add((row["q"], row["w"], row["d"]), row["charge"], "boundary affine")
    for row in initial["upper_boundary"]:
        for q in row["q"]:
            add((q, row["w"], row["d"]), row["charge"], "boundary high weights")
    for row in initial["boundary"]:
        for q in row["q"]:
            add((q, 12, row["d"]), row["population_bound"], "boundary twelve")
    tail = universe - assigned.keys()
    require(len(tail) == 68 and set(initial["remaining"]) == tail, "tail census")
    low = results["low"]
    require(
        low["agreements"] == A and low["remaining_population"] == REGULAR, "low marking and reserve"
    )
    low_bounds = {(q, w, d): bill for q, w, d, bill in low["charges"]}
    require(len(low_bounds) == 55 and len(low_bounds.keys() & tail) == 48, "low coverage")
    for key in sorted(tail):
        if key[1] <= 10:
            add(key, low_bounds[key], "full-fibre")
    early = results["early"]["rows"]
    require([r["degree"] for r in early] == [22, 23, 24], "early degrees")
    for row in early:
        require(not row["failed"] and row["agreements"] == A, "early exclusion")
        for q in (1, 2):
            add((q, 11, row["degree"]), row["charge"], "graded eleven")
    weighted = results[25]
    require(
        weighted["hits"] <= A and weighted["endpoint"] <= weighted["hits"],
        "inherited weighted degree-25 marking",
    )
    for q in (1, 2):
        rows = [r for r in weighted["rows"] if r["q"] == q]
        require(
            [r["grades"][0] for r in rows] == list(range(75, 98)),
            "complete actual weighted degree-25 grades",
        )
        require(
            all(r["degree"] == 25 and r["target_surplus"] > 0 for r in rows),
            "strict weighted comparisons",
        )
        add((q, 11, 25), max(r["charge"] for r in rows), "weighted affine eleven")
    for d in range(26, 29):
        report = results[d]
        require(report["hits"] == A and report["required_population"] == REGULAR, "late reserve")
        for q in (1, 2):
            rows = [r for r in report["rows"] if r["q"] == q]
            require([r["grade"] for r in rows] == list(range(d, d + 12)), "all actual grades")
            require(
                all(r["surplus"] > 0 and r["excess_coefficient"] >= 0 for r in rows), "all excesses"
            )
            add((q, 11, d), max(r["charge"] for r in rows), "marked affine eleven")
    twelve = results["twelve"]
    require(twelve["hits"] == 722000000 <= A, "weight-twelve marking")
    for d, bill in twelve["population_bounds"].items():
        for q in (1, 2):
            add((q, 12, d), bill, "weight twelve")
    require(assigned.keys() == universe, "all shapes excluded")
    require(
        sizes
        == {
            "primary": 172,
            "boundary affine": 14,
            "boundary high weights": 8,
            "boundary twelve": 6,
            "full-fibre": 48,
            "graded eleven": 6,
            "marked affine eleven": 6,
            "weighted affine eleven": 2,
            "weight twelve": 6,
        },
        "partition sizes",
    )
    require(N - A >= 351450000, "target safe error count")
    summary = dict(
        agreements=A,
        first_failure_at_least=N - A + 1,
        gain_over_combined_722293=N - A - 351448824,
        gain_over_lane16=N - A - 351449266,
        largest_moment_schedule=max(n for _, n in low["moment_rows"]),
        inventory=len(assigned),
        partition=sizes,
        largest_bound=max(v for v, _ in assigned.values()),
        largest_tail_bound=max(assigned[key][0] for key in tail),
        regular_population=REGULAR,
        evidence="Exact replay of written geometry; no operational Lean LIST or MCA theorem",
    )
    print("VERIFIED", summary, flush=True)
    return dict(
        summary=summary, bounds=[[*k, *assigned[k]] for k in sorted(assigned)], checks=results
    )


def matrix_rank(m, W, V, c, caps, prime):
    exps = [
        e
        for e in product(range(V + 1), repeat=5)
        if sum(e) <= V
        and sum(j * e[j] for j in range(5)) <= W
        and e[4] <= c
        and all(al * sum(e) + be * sum(e[1:]) <= h for al, be, h in caps)
    ]
    basis = {}
    rank = 0
    for e in exps:
        terms = {}
        for ks in product(*(range(v + 1) for v in e[1:])):
            power = e[0] + sum(ks)
            out = (
                e[0] + e[1] - ks[0],
                ks[0] + e[2] - ks[1],
                ks[1] + e[3] - ks[2],
                ks[2] + e[4] - ks[3],
                ks[3],
            )
            coeff = prod(comb(v, k) for v, k in zip(e[1:], ks)) % prime
            if coeff:
                terms[(out, power)] = coeff
        for level in range(m):
            col = {(out, p + level): coeff for (out, p), coeff in terms.items() if p + level < m}
            while col:
                pivot = min(col)
                if pivot not in basis:
                    inv = pow(col[pivot], -1, prime)
                    basis[pivot] = {key: v * inv % prime for key, v in col.items()}
                    rank += 1
                    break
                z = col[pivot]
                for key, v in basis[pivot].items():
                    nv = (col.get(key, 0) - z * v) % prime
                    if nv:
                        col[key] = nv
                    elif key in col:
                        del col[key]
    return rank


def marked_controls():
    """Replay the signed-cost controls for the earlier joint comparison."""
    checked = 0
    for n in range(1, 5):
        for contacts in product(range(4), repeat=n):
            for mask in product((0, 1), repeat=n):
                A = sum(mask)
                B = sum(g * hit for g, hit in zip(contacts, mask))
                for cost in ((3, 9, 10, 5), (-4, 2, -1, 1)):
                    for price in (0, 1, 2, 5):
                        M = max(cost)
                        tilted = max(c - price * g for g, c in enumerate(cost))
                        require(
                            sum(cost[g] for g in contacts) <= (n - A) * M + A * tilted + price * B,
                            "independent marked-set inequality",
                        )
                        checked += 1
    require(checked == 37440, "marked-control coverage")
    joint = 0
    for n in range(1, 5):
        for contacts in product(range(4), repeat=n):
            for mask in product((0, 1), repeat=n):
                A = sum(mask)
                B = sum(g * hit for g, hit in zip(contacts, mask))
                for cost in ((3, 9, 10, 5), (-4, 2, -1, 1)):
                    for debit_price in (-5, -2, 0, 3):
                        order_price = 5
                        total_price = order_price + debit_price
                        tilted = max(c - debit_price * g for g, c in enumerate(cost))
                        # Test a strict upper budget as well as equality.
                        for slack in (0, 2):
                            require(
                                sum(cost[g] for g in contacts) + order_price * B
                                <= (n - A) * max(cost) + A * tilted + total_price * (B + slack),
                                "independent joint marked-set inequality",
                            )
                            joint += 1
    require(joint == 74880, "joint-control coverage")
    return dict(ordinary=checked, joint=joint)


def controls():
    tests = 0
    for V, W, c, m in product((2, 3), (3, 5), (0, 1), (2, 4)):
        for h, K in ((V + 1, 2 * V + 1), (V + 2, 2 * V + 2), (2 * V, 3 * V)):
            caps = ((1, 1, h), (2, 1, K))
            exps = [
                e
                for e in product(range(V + 1), repeat=5)
                if sum(e) <= V
                and sum(i * e[i] for i in range(5)) <= W
                and e[4] <= c
                and all(al * sum(e) + be * sum(e[1:]) <= cap for al, be, cap in caps)
            ]
            expected = (
                len(exps),
                sum(map(sum, exps)),
                sum(sum(i * e[i] for i in range(5)) for e in exps),
            )
            for k in (101, 100003):
                require(moments(W, V, c, caps, k) == expected, "direct multi-cut moments")
                r = rank(m, W, V, c, caps, k)
                for prime in (2, 3, 101):
                    require(
                        matrix_rank(m, W, V, c, caps, prime) == r, "actual multi-cut chart matrix"
                    )
            tests += 1
    result = dict(multi_cut_supports=tests, chart_matrices=tests * 3, joint=marked_controls())
    print("PASS independent controls", result, flush=True)
    return result


def main():
    parser = argparse.ArgumentParser(description=__doc__, allow_abbrev=False)
    parser.add_argument("--agreements", type=int, default=HITS)
    parser.add_argument("--jobs", type=int, choices=(1, 2, 3, 4), default=1)
    parser.add_argument("--component", choices=tuple(map(str, PIECES)) + ("controls",))
    parser.add_argument("--report", type=Path)
    args = parser.parse_args()
    memory_limit()
    require(722283000 <= args.agreements <= 722291824, "supported marking interval")
    if args.component == "controls":
        report = controls()
    elif args.component:
        name = int(args.component) if args.component.isdigit() else args.component
        report = part((name, args.agreements))[1]
    else:
        cc = controls()
        with get_context("spawn").Pool(args.jobs, maxtasksperchild=1) as pool:
            results = dict(
                pool.imap_unordered(part, ((name, args.agreements) for name in PIECES), chunksize=1)
            )
        report = combine(args.agreements, results)
        report["controls"] = cc
    if args.report:
        from scripts.probes.fourth_order_lists.affine_multigrade import json_default

        args.report.write_text(json.dumps(report, indent=2, default=json_default) + "\n")


if __name__ == "__main__":
    main()
