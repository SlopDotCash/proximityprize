"""Exact marked-contact dual and full joint-list replay. See contact-histogram.md.

Run with python3 -B -m scripts.probes.fourth_order_lists.contact_histogram.
The original combined_722298 replay remains available with its own defaults.
"""

import argparse
import json
from fractions import Fraction as F
from itertools import combinations
from math import ceil, lcm
from multiprocessing import get_context
from pathlib import Path

from . import combined_722298 as base
from .combined_722298 import N, REGULAR, require

D = N // 2 - 1
HITS = 722296729
TILTED = 722296113
RETUNED = 722294222


def optimum(loss, A, limit, excess, unused):
    """Exact primal/dual optimum for the marked histogram relaxation.

    Unmarked sites take a maximum debit. The piecewise affine lower envelope
    attains its maximum at an endpoint or a pairwise intersection. A mixture
    of at most two contacts certifies equality, even on the price boundary.
    """
    require(A > 0 and min(loss) == 0 and excess > 0 and unused > 0, "LP input")
    points = {-F(unused), F(excess)}
    for i, j in combinations(range(len(loss)), 2):
        p = F(loss[i] - loss[j], j - i)
        if -unused < p < excess:
            points.add(p)

    def trial(p):
        offset = min(v + p * g for g, v in enumerate(loss))
        return A * offset - limit * p, p, offset

    value, price, offset = max(map(trial, points))
    active = [g for g, v in enumerate(loss) if v + price * g == offset]
    left, right = min(active), max(active)
    total = min(max(limit, A * left), A * right)
    high = F(total - A * left, right - left) if right > left else F(0)
    low = A - high
    e, u = max(0, total - limit), max(0, limit - total)
    require(-unused <= price <= excess and value >= 0, "dual box")
    require(all(v >= offset - price * g for g, v in enumerate(loss)), "all contacts")
    require(min(low, high) >= 0 and low * left + high * right == limit + e - u,
            "primal balance")
    require(low * loss[left] + high * loss[right] + excess * e + unused * u == value,
            "zero duality gap")
    return dict(price=price, offset=offset, gain=value, marks=[(left, low), (right, high)],
                e=e, u=u)


def dual(row, A, d, rho, order):
    """Scale both numerator and slope by the same positive denominator."""
    limit = d * D - 11 + A - D + 4
    worst = max(row["debits"])
    require(all((worst - v) % N == 0 for v in row["debits"]), "per-site debits")
    loss = [(worst - v) // N for v in row["debits"]]
    solution = optimum(loss, A, limit, row["excess_coefficient"], rho * row["z"])
    price, offset = solution["price"], solution["offset"]
    scale = lcm(price.denominator, offset.denominator)
    old, old_slope = row["surplus"], row["denominator"]
    require(old_slope == (order - rho) * row["z"], "original slope")
    margin = (old + solution["gain"]) * scale
    slope = (old_slope + offset - price) * scale
    require(slope > 0 and margin.denominator == slope.denominator == 1, "integer line")
    end = A - ceil(margin / slope) + 1
    require(0 < margin - (A - end) * slope <= slope, "strict endpoint")
    return dict(row, original_surplus=old, original_slope=old_slope,
                histogram=dict(scale=scale, price=int(scale * price), offset=int(scale * offset),
                               marks=[(g, str(m)) for g, m in solution["marks"]],
                               e=solution["e"], u=solution["u"]),
                surplus=int(margin), denominator=int(slope), floor=margin // slope,
                least_integer_marking=end)


def retuned(d, q, grade):
    """Four degree-25 rows, storing the order at contact 19 to show the scale."""
    from . import affine_degree_schedule as late

    profiles = {
        (1, 31): (577860, 979505, 115135, 1270500, 727173, 9552),
        (2, 31): (580060, 979895, 110735, 1272250, 727698, 9549),
        (1, 32): (23122800, 39152120, 4699200, 50145000, 29067020, 381132),
        (2, 32): (581060, 981975, 109885, 1258250, 729048, 9548),
    }
    if d == 25 and (q, grade) in profiles:
        W, V, c, h, m, rho = profiles[q, grade]
        return W, V, c, h, m + 19 * rho, rho
    return late.schedule(d, q, grade)


def choose(d, q, grade):
    from . import affine_degree_schedule as late

    W, V, c, h, b, rho = late.schedule(d, q, grade)
    if (d, q, grade) == (25, 2, 32):
        b = 908200
    return W, V, c, h, b, rho


def tilted(row, A, d, rho, order):
    """On failure of the first comparison, raise orders on the low-contact sites."""
    result = dual(row, A, d, rho, order)
    if order != 908200:
        return result
    from . import graded_eleven as ge

    nr = ge.nr
    require(d == 25 and nr.A == 722000000 <= A <= HITS, "degree and marking")
    require(row["worst_contacts"] == [19] and row["surplus"] < 0, "binding contact")
    loss = [(max(row["debits"]) - v) // N for v in row["debits"]]
    C = loss[18]
    alpha = F(HITS, N)
    require(C > 0 and alpha * row["excess_coefficient"] >= C, "height slope")
    require(all(alpha * (loss[i] - C) >= C * (18-i) for i in range(19)),
            "low contact prices")
    Z, S, J, K, _ = nr.setup(nr.SPEC)
    m, W, V, c, h = nr.SPEC
    require(W <= 577460 and V <= 980545, "dominated section caps")
    mass = ge.early.mass(25, 85)
    t = 12600
    require(0 < t <= m * (1 - nr.alpha) and N * (m+t) + 5 < ge.ep.BUDGET,
            "curvature and characteristic")
    S += m * (A - nr.A) * Z
    gap = 19 * A - (25 * D - 11 + A - D + 4)
    price = (Z * t * alpha + J * t**2 / 2 + 2 * K * t) / C
    margin = S + (t * gap - A) * Z - (A - D + 4) * mass + price * row["surplus"]
    slope = (m + 18 * t - 1) * Z - mass + price * row["denominator"]
    scale = lcm(margin.denominator, slope.denominator)
    require(0 < margin <= slope, "strict tilted endpoint")
    return dict(result, signed_surplus=result["surplus"], signed_slope=result["denominator"],
                tilt=dict(source=list(nr.SPEC), Z=Z, S=S, J=str(J), K=K, shift_mass=mass,
                          low_price=C, displacement=t, upper_hit_fraction=str(alpha),
                          scale=scale, multiplier=str(price)),
                surplus=int(margin * scale), denominator=int(slope * scale),
                floor=margin // slope, least_integer_marking=A)


def controls():
    # Grid 6, marking 4, bound 10. Four contacts at 3 cannot fit with e=0.
    # A tie at 2 and 3 permits two of each and zero loss.
    require(optimum([12, 8, 3, 0], 4, 10, 5, 8)["gain"] == 6, "infeasible maximum")
    require(optimum([12, 8, 0, 0], 4, 10, 5, 8)["gain"] == 0, "feasible tie")
    require(optimum([0, 4], 3, 1, 8, 2)["gain"] == 2, "unused capacity")
    require(optimum([4, 0], 3, 1, 1, 8)["gain"] == 2, "excess boundary")
    require(optimum([0, 50, 3], 3, 3, 8, 8)["gain"] == F(9, 2), "rational optimum")


def piece(name, hits):
    if name == 25:
        from . import affine_degree_schedule as late

        if hits == RETUNED:
            report = late.verify(hits, degrees=(25,), dual=dual, choose=retuned)
            require(report["least_integer_marking"] == hits, "retuned endpoint")
            return report
        if hits == TILTED:
            report = late.verify(hits, degrees=(25,), dual=tilted, choose=choose)
            require([(r["q"], r["grade"]) for r in report["rows"] if "tilt" in r] ==
                    [(2, 32)], "one displaced comparison")
            return report
        report = late.verify(hits, degrees=(25,), dual=dual)
        fixed = {(r["q"], r["grade"]) for r in report["rows"] if r["original_surplus"] <= 0}
        require(fixed == {(1, 32), (2, 30), (2, 31), (2, 32)}, "corrected rows")
        return report
    if name == "low":
        from . import fibre_low_weight as low

        def zero_content(cutoff):
            er, u, e = low.af.er, low.af.u, low.af.e
            SOURCE8, REPORT = low.SOURCE8, low.REPORT
            m, W, v, c, j, price = e.AFFINE[22]
            p, q, z, y, constant = u.supports(22, (m, W, v, c))
            L = m + price * j
            left = (hits * L - price * (22 * D - 8 + low.G)) * z + constant + (22 * D - 8) * y
            worst = max(
                N * (er.rank(L - price * g, p) - er.rank(L - price * g - g, q))
                for g in range(31)
            )
            require(cutoff == (worst - left) // (y - price * z) + 1, "degree-22 cutoff")
            # Length eight, coefficient of Y1^8 with 13 simple ordinate
            # roots. At most D+e sites can lose its leading coefficient.
            require((m, W, v, c, j, price) == (50000, 43030, 67183, 8831, 17, 835),
                    "degree-22 support")
            _, ds, _, states, _ = er.ceilings(8, (1,) * 13)
            require(ds == [13] and max(g for g, _, h in states if h == 0) == 13,
                    "independent Newton control")
            require(v <= SOURCE8[2] and W <= SOURCE8[1], "section caps")
            debits = [
                er.rank(L - price * g, p) - er.rank(L - price * g - g, q)
                for g in range(31)
            ]
            require(N * max(debits) == worst, "per-site normalization")
            loss = max(debits) - max(debits[:14])
            X = y - price * z
            corrected = left - worst + X * (N - D)
            require(loss >= X > 0 and corrected > 0, "thirteen-root coefficient")
            REPORT["zero_content"] = dict(debits=debits, loss=loss, excess=X,
                                          old=left-worst, surplus=corrected)
            print("zero content", loss, X, corrected, flush=True)

        cover = low.verify(hits, reserve_check=zero_content)
        report = low.REPORT
        require(len(cover) == 55 and report["remaining_population"] == REGULAR, "low cover")
        length = max(n for _, n in report["moment_rows"])
        require(len(report["moment_rows"]) == 1208 and length > 0, "actual moment lengths")
        if hits != RETUNED:
            require(length == (31 if hits == HITS else 32), "earlier schedule length")
        require(report["zero_content"]["surplus"] == 430517362834850043126840273 +
                (hits - HITS) * 20800942703844047078400,
                "degree-22 independent check")
        return report
    return base.part(name, hits)


def main():
    parser = argparse.ArgumentParser(description=__doc__, allow_abbrev=False)
    parser.add_argument("--jobs", type=int, choices=range(1, len(base.PIECES) + 1), default=1)
    parser.add_argument("--report", type=Path)
    version = parser.add_mutually_exclusive_group()
    version.add_argument("--pilot", action="store_true", help="replay the original histogram bound")
    version.add_argument("--displaced", action="store_true", help="replay the common bias bound")
    args = parser.parse_args()
    require(__debug__, "Inherited exact checks require assertions enabled")
    controls()
    hits = HITS if args.pilot else TILTED if args.displaced else RETUNED
    with get_context("spawn").Pool(args.jobs, maxtasksperchild=1) as pool:
        rows = pool.starmap(piece, [(name, hits) for name in base.PIECES], chunksize=1)
        reports = dict(zip(base.PIECES, rows, strict=True))
    expected = {HITS: 351445096, TILTED: 351445712, RETUNED: 351447603}
    result = base.combine(reports, hits, expected[hits])
    require(result["summary"]["inventory"] == 268 and result["summary"]["tail"] == 68,
            "complete inventory")
    largest = {HITS: 11420927286819433795585197869311776762,
               TILTED: 11789344296071673595442784897354092139,
               RETUNED: reports[25]["maximum_charge"]}[hits]
    require(result["summary"]["largest_tail_bound"] == largest,
            "recomputed population")
    if args.report:
        args.report.write_text(json.dumps(result, indent=2) + "\n")


if __name__ == "__main__":
    main()
