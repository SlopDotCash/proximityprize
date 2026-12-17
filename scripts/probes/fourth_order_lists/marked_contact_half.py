"""Exact marked-contact refinement of the complete half-rate LIST certificate.

Run as a module. Geometry is written in marked-contact-half.md; this program
checks integer/rational certificates, not an end-to-end Lean list theorem.
The cone, chart and residual engines are inherited from combined_722298.
"""

import argparse
import json
import resource
from fractions import Fraction as F
from itertools import product
from math import ceil
from multiprocessing import get_context
from pathlib import Path
from types import SimpleNamespace
from unittest.mock import patch
from . import affine_degree_schedule as a

HITS = 722296513
REGULAR = a.REMAINING
PIECES = ("initial", "low", "early", "twelve", 25, 26, 27, 28)
require = a.require


def upper_hull(costs):
    hull = []
    for g, value in enumerate(costs):
        while len(hull) >= 2:
            i, x = hull[-2]
            j, y = hull[-1]
            if (y - x) * (g - j) > (value - y) * (j - i):
                break
            hull.pop()
        hull.append((g, value))
    return hull


def prices(costs, sigma, exhaustive=False):
    result = {F(0), F(sigma)}
    pairs = (
        ((i, costs[i]), (j, costs[j]))
        for i in range(len(costs)) for j in range(i + 1, len(costs))
    ) if exhaustive else zip(upper_hull(costs), upper_hull(costs)[1:])
    for (i, x), (j, y) in pairs:
        price = F(y - x, j - i)
        if 0 <= price <= sigma:
            result.add(price)
    return sorted(result)


def priced_row(A, d, row, exhaustive=False):
    costs = [v // a.N for v in row["debits"]]
    require(all(v % a.N == 0 for v in row["debits"]), "local costs integral")
    M = max(costs)
    budget = d * a.D - 11 + A - a.D + 4
    results = []
    for price in prices(costs, row["excess_coefficient"], exhaustive):
        num, den = price.as_integer_ratio()
        tilted = max(den * v - num * g for g, v in enumerate(costs))
        margin = den * row["left"] - (a.N - A) * den * M - A * tilted - num * budget
        slope = den * row["denominator"] + den * M - tilted - num
        require(slope > 0, "positive marking slope")
        endpoint = A - margin // slope + (margin % slope == 0)
        results.append((endpoint, price, margin, slope, tilted))
    endpoint, price, margin, slope, tilted = min(results)
    num, den = price.as_integer_ratio()
    sigma = den * row["excess_coefficient"] - num
    require(sigma >= 0, "all nonnegative height excesses")
    return dict(price_num=num, price_den=den, maximum=M, tilted=tilted,
                surplus=margin, denominator=slope, excess_coefficient=sigma,
                least_integer_marking=endpoint,
                active_contacts=[g for g, v in enumerate(costs)
                                 if den * v - num * g == tilted])


def dual_controls():
    """Independent all-pairs breakpoints and integer population enumeration."""
    cases = 0
    for costs in product(range(3), repeat=4):
        for sigma in (0, 1, 3):
            for budget in range(7):
                def bound(p):
                    return 2 * max(v - p * g for g, v in enumerate(costs)) + p * budget
                x = min(map(bound, prices(costs, sigma)))
                y = min(map(bound, prices(costs, sigma, True)))
                require(x == y, "hull versus every pair")
                actual = max(costs[i] + costs[j] for i in range(4) for j in range(4)
                             if i + j <= budget)
                require(actual <= x, "direct contact-population bound")
                cases += 1
    print("PASS independent dual controls", cases, flush=True)
    return cases


def degree25(A):
    report = {"hits": A, "rows": [], "direct_controls": a.small_checks(),
              "matrix_controls": a.matrix_checks(), "dual_controls": dual_controls()}
    for q in (1, 2):
        for grade in range(25, 37):
            W, V, c, h, b, rho = a.schedule(25, q, grade)
            if grade == 30:
                b = 908500
            if (q, grade) == (2, 32):
                h = 1254000
            require(4 * c <= W <= V < a.D + 1 - 2600 and h >= V, "source guards")
            require(4 * (c - q) <= W - 11 <= V - 25 and h - grade >= V - 25,
                    "multiplier guards")
            require(b * a.N + 5 < a.BUDGET, "witness characteristic")
            raw = a.comparison(A, 25, q, grade, h, 101, rho, b, (W, V, c))
            require(raw == a.comparison(A, 25, q, grade, h, 100003, rho, b, (W, V, c)),
                    "independent cone specialization")
            row = priced_row(A, 25, raw)
            require(row == priced_row(A, 25, raw, True), "all-pairs dual certificate")
            require(row["surplus"] > 0, ("priced comparison", q, grade))
            charge = ceil(F(8, 3) * (a.D + 81)**3 *
                          F(a.fc.phi288(25, 12, 25, 11, V, W), 288))
            require(charge < REGULAR, "section population")
            row.update(degree=25, q=q, grade=grade, support=[W, V, c, h],
                       order=b, rho=rho, charge=charge, raw=raw)
            report["rows"].append(row)
            print("PASS marked", q, grade, row["least_integer_marking"],
                  row["active_contacts"], flush=True)
    report["least_integer_marking"] = max(r["least_integer_marking"] for r in report["rows"])
    report["maximum_charge"] = max(r["charge"] for r in report["rows"])
    require(report["least_integer_marking"] == HITS, "fixed-schedule endpoint")
    return report


def newton_controls(low, states):
    """Independent rational-slope knapsack; pair costs use pairwise minima."""
    d, r = 13, 8
    slopes = sorted({F(j, t) for t in range(1, d + 1) for j in range(t + 1)})
    bydegree = [{()}] + [set() for _ in range(d)]
    for slope in slopes:
        old = [s.copy() for s in bydegree]
        for used in range(d + 1):
            for size in range(slope.denominator, d - used + 1, slope.denominator):
                bydegree[used + size].update(p + (slope,) * size for p in old[used])
    rows = {}
    loss = low.af.er.nw.LOSS[r] + (0,) * 25
    for vs in bydegree[d]:
        pair = 2 * sum(min(x, y) for i, x in enumerate(vs) for y in vs[i + 1:])
        require(pair.denominator == 1, "integral pair valuation")
        faces = []
        for value in sorted({F(0), F(1)} | set(vs)):
            if value == 1:
                continue
            prefix = sum(v for v in vs if v <= value)
            tail = sum(v > value for v in vs)
            require(prefix.denominator == 1, "integral Newton vertex")
            faces.append((int(prefix), tail))
        for h in range(r + 1):
            g = min(r + h + u + t - loss[h + u] for u, t in faces)
            key = (g, (int(pair),))
            rows[key] = min(h, rows.get(key, r + 1))
    actual = {(g, c, h) for (g, c), h in rows.items()}
    require(len(bydegree[d]) == 1656 and actual == set(states),
            "independent Newton states and pair valuations")
    require(max(16*g - 38*h - c[0] for g, c, h in actual) == 162,
            "independent sharp joint cap")
    print("PASS independent Newton controls", len(bydegree[d]), len(actual), flush=True)


def reserved(low, cutoff):
    """Recheck all three grades with a larger total-degree cap, same bill."""
    u, er, ep = low.af.u, low.af.er, low.ep
    M, D, N, A = u.M, low.D, low.N, low.A
    m, W, v, c, H, d, j = 266125, 228935, 359407, 46981, 805000, 22, 17
    require(W <= low.SOURCE8[1] and v <= low.SOURCE8[2], "unchanged section charge")
    require(4*c <= W <= v < D + 1 - 2600 and 2*m*N + 5 < ep.BUDGET, "reserved guards")
    _, ds, _, states, _ = er.ceilings(8, (1,)*13)
    require(ds == [13] and len(states) == 1992, "complete Newton states")
    newton_controls(low, states)
    cap = max(16*g - 38*h - cs[0] for g, cs, h in states)
    require(cap == 162, "joint contact/content/pair cap")
    sp = (W, v, c, ((2, 1, H),))
    Z, T, U = ep.hl.dimensions(SimpleNamespace(W=W, v=v, c=c), sp[3])
    R = er.rank(m, sp)
    require(R == ep.hl.rank(m, *sp, k=101)[2], "source rank specialization")
    for mu in (50, 51, 52):
        require(4*(c-1) <= W-8 <= v-d and H-mu >= 2*(v-d), "reserved multiplier")
        mp = (W-8, v-d, c-1, ((2, 1, H-mu),))
        Y, t, b = ep.hl.dimensions(SimpleNamespace(W=W-8, v=v-d, c=c-1), mp[3])
        require(Z > Y > 0, "reserved quotient")
        for order in (m-j, m-j-1):
            require(er.rank(order, mp) == ep.hl.rank(order, *mp, k=101)[2],
                    "multiplier rank specialization")
        slope = er.rank(m-j, mp) - er.rank(m-j-1, mp)
        require(0 <= slope <= Y, "supporting slope")
        offset = R - er.rank(m-j, mp) - j*slope
        price = F(M*slope, 16*Y)
        cp = 38*price
        require(cp >= M and 24*price <= cp, "content and pair heights")
        debit = max(M*(offset+slope*g)-Y*(cp*h+price*cs[0]) for g, cs, h in states)
        require(debit == M*offset + F(M*slope*162, 16), "sharp joint debit")
        left = m*A*(Z-Y)-D*(T-t)+U-b+(21*D-8)*Y
        surplus = M*left-Y*price*156*D-N*debit-Y*(cp-M)*(cutoff+D)
        require(surplus > 0, ("reserved comparison", mu))
        record = dict(grade=mu, floor=int(surplus//(M*Y)), states=len(states),
                      price_num=price.numerator, price_den=price.denominator,
                      support=[m,W,v,c,H], cutoff=cutoff, joint_cap=cap)
        low.REPORT.setdefault("marked_reserved", []).append(record)
        # Preserve the report schema consumed by the inherited coverage checks.
        low.REPORT.setdefault("graded_reserved", []).append([mu, record["floor"], len(states)])
        print("PASS joint reserved", record, flush=True)


def part(name):
    resource.setrlimit(resource.RLIMIT_AS, (4*1024**3, 4*1024**3))
    require(__debug__, "Inherited verifiers require enabled assertions")
    if name == 25:
        return degree25(HITS)
    if name == "low":
        from . import fibre_low_weight as low
        with patch.object(low, "graded_reserved", lambda cutoff: reserved(low, cutoff)):
            cover = low.verify(HITS)
        require(len(cover) == 55 and low.REPORT["remaining_population"] == REGULAR,
                "complete low-weight coverage")
        require(len(low.REPORT["moment_rows"]) == 1208 and
                max(n for _, n in low.REPORT["moment_rows"]) == 32, "moment schedules")
        return low.REPORT
    from . import combined_722298 as inherited
    # Each child is fresh: no marking-dependent cache survives another marking.
    inherited.HITS = HITS
    return inherited.part(name)


def combine(results):
    from . import graded_moments as kernel, combined_722349 as earlier
    universe = frozenset(earlier.outer.old.ref.rs.TERMINAL)
    require(len(universe) == 268 and universe == kernel.TERMINAL, "two residual inventories")
    require(kernel.REMAINING == REGULAR == earlier.outer.old.ref.REMAINING, "reserve")
    require(earlier.outer.old.ref.rs.ap.A == 722000000 <= HITS, "residual marking")
    bounds = {}
    def add(key, bill, source):
        require(key in universe and key not in bounds, ("unique case", key))
        require(type(bill) is int and 0 < bill < REGULAR, ("population", key, bill))
        bounds[key] = (bill, source)
    initial = results["initial"]
    require(initial["hits"] == 722283000 <= HITS, "initial marking")
    cuts = initial["primary"]
    require([(r["w"],r["d"]) for r in cuts] ==
            [(8,40),(9,37),(10,35),(11,31),(12,28),(13,23)], "initial cuts")
    for key in sorted(universe):
        _, w, d = key
        bills = [r["charge"] for r in cuts if w >= r["w"] and d >= r["d"]]
        if bills:
            add(key, min(bills), "primary")
    require(len(bounds) == 172, "primary count")
    for r in initial["affine"]:
        add((r["q"],r["w"],r["d"]),r["charge"],"boundary affine")
    for r in initial["upper_boundary"]:
        for q in r["q"]:
            add((q,r["w"],r["d"]),r["charge"],"upper weights")
    for r in initial["boundary"]:
        for q in r["q"]:
            add((q,12,r["d"]),r["population_bound"],"boundary twelve")
    remaining = universe - bounds.keys()
    require(len(remaining) == 68 and set(initial["remaining"]) == remaining, "tail partition")
    low = {(q,w,d):bill for q,w,d,bill in results["low"]["charges"]}
    require(len(low) == 55 and len(low.keys() & remaining) == 48, "low intersection")
    for key in sorted(remaining):
        if key[1] <= 10:
            add(key,low[key],"marked low weights")
    for r in results["early"]["rows"]:
        require(r["agreements"] == HITS and not r["failed"], "early marking")
        for q in (1,2):
            add((q,11,r["degree"]),r["charge"],"graded eleven")
    for d in range(25,29):
        report = results[d]
        require(report["hits"] == HITS and report["least_integer_marking"] <= HITS,
                "late marking")
        for q in (1,2):
            rows = [r for r in report["rows"] if r["q"] == q]
            require([r["grade"] for r in rows] == list(range(d,d+12)), "grade coverage")
            require(all(r["degree"] == d and r["surplus"] > 0 for r in rows), "late strictness")
            add((q,11,d),max(r["charge"] for r in rows),"marked eleven" if d == 25 else "affine eleven")
    require(results["twelve"]["hits"] == 722000000 <= HITS, "twelve marking")
    for d,bill in results["twelve"]["population_bounds"].items():
        for q in (1,2):
            add((q,12,d),bill,"weight twelve")
    require(bounds.keys() == universe, "all 268 triples")
    require(a.N-HITS+1 == 351445312 and 351445312-351443842 == 1470, "endpoint gain")
    require(6*HITS >= a.N and 10*(HITS-a.D-1) >= a.N, "geometric marking guards")
    summary = dict(agreements=HITS,first_failure_at_least=a.N-HITS+1,gain=1470,
                   inventory=len(bounds),regular_population=REGULAR,
                   largest_bound=max(v[0] for v in bounds.values()),
                   largest_tail_bound=max(bounds[key][0] for key in remaining))
    print("PASS complete marked LIST certificate", summary, flush=True)
    return dict(summary=summary,bounds=[[*key,*bounds[key]] for key in sorted(bounds)],checks=results)


def main():
    parser = argparse.ArgumentParser(description=__doc__, allow_abbrev=False)
    parser.add_argument("--jobs", type=int, choices=(1,2,3,4), default=1)
    parser.add_argument("--part", choices=tuple(map(str,PIECES)))
    parser.add_argument("--report", type=Path)
    args = parser.parse_args()
    require(__debug__, "Run without -O")
    if args.part:
        name = int(args.part) if args.part.isdigit() else args.part
        report = part(name)
    else:
        with get_context("spawn").Pool(args.jobs,maxtasksperchild=1) as pool:
            results = dict(zip(PIECES,pool.map(part,PIECES,chunksize=1),strict=True))
        report = combine(results)
    if args.report:
        args.report.write_text(json.dumps(report,indent=2)+"\n")


if __name__ == "__main__":
    main()
