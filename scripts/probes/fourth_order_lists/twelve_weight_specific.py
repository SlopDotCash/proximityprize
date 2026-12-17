"""Exact weight-specific contact bands and standalone weight-twelve checks.

Only standard-library arithmetic and in-tree exact engines are used. All
checks use explicit exceptions and remain active under python -O. See
../../../docs/research/proximity-gap/twelve-weight-specific.md.
"""

import argparse
from functools import cache
from contextlib import contextmanager
import json
from itertools import product
from pathlib import Path

if __package__:
    from . import graded_moments as c
else:
    import graded_moments as c

BANDS = {
    4: (4, 3, 2, 1),
    5: (5, 3, 2, 1, 1),
    6: (6, 4, 2, 2, 1, 1),
    7: (7, 4, 3, 2, 1, 1, 1),
    8: (8, 5, 3, 2, 2, 1, 1, 1),
    9: (9, 5, 3, 2, 2, 1, 1, 1, 1),
    10: (10, 6, 4, 3, 2, 2, 1, 1, 1, 1),
    11: (11, 7, 4, 3, 2, 2, 2, 1, 1, 1, 1),
    12: (12, 8, 4, 3, 2, 2, 2, 2, 1, 1, 1, 1),
}


def band_checks():
    """Use ALL 155 columns; no last-degree restriction is needed."""
    w = 12
    terms = sorted(
        (
            e
            for e in product(*(range(w // j + 1) for j in range(1, 5)))
            if c.weight(e) <= w
        ),
        key=lambda e: (c.weight(e), sum(e), e),
    )
    cols = {e: c.expand(e) for e in terms}
    tests = targets = improvements = 0
    for r, band in BANDS.items():
        c.require(
            len(band) == band[0] == r and tuple(sorted(band, reverse=True)) == band,
            "band shape",
        )
        for u, loss in enumerate(band):
            keys = [e for e in terms if c.weight(e) > w - loss]

            def row(e):
                return {i: cols[f][e] for i, f in enumerate(keys) if cols[f][e]}

            basis = {}
            for e in terms:
                if c.weight(e) < w - u or (c.weight(e) == w and sum(e) < r):
                    c.independent(basis, row(e))
            for e in terms:
                if c.weight(e) == w and sum(e) == r:
                    c.require(
                        not c.independent(basis, row(e)),
                        ("weight-specific band", r, u, loss, e),
                    )
                    targets += 1
            improvements += loss > c.BANDS[r][u]
            tests += 1
    c.require(len(terms) == 155 and tests == 72 and targets > 0, "band census")
    result = {
        "columns": len(terms),
        "bands": tests,
        "targets": targets,
        "improved_entries": improvements,
    }
    print("PASS weight-specific bands", result, flush=True)
    return result


# The agreement floor of the inherited residual census.
A, N, D, M = 722000000, c.N, c.D, c.M
G = A - D + 4
F = c.F


@contextmanager
def parameters():
    old = c.BANDS.copy()
    c.BANDS.update(BANDS)
    c.states.cache_clear()
    c.local_prices.cache_clear()
    try:
        with c.marking(A):
            yield
    finally:
        c.BANDS.clear()
        c.BANDS.update(old)
        c.states.cache_clear()
        c.local_prices.cache_clear()


def source_check():
    sp = c.SPEC
    m, W, V, cc, H = sp
    c.source_guards(sp, A)
    src = c.source(sp, A)
    c.require(src == c.source(sp, A, 100003), "source specializations")
    Z, P, U, R, S = src
    box = [(0, 0), (0, W), (0, W), (0, W), (0, cc), (0, 0)]
    PP = c.fc.count(box, [c.p - W])
    HH = (H - 3 * V) // 2
    steps = 8
    counts = []
    c.require(PP == c.fc.count(box, [c.p - W], 100003), "curvature tuple count")
    for ii in range(1, steps + 1):
        xx = min(HH, (V + 3 * HH - m - m * ii * (N - A) // (N * steps) - 1) // 4)
        c.require(
            xx <= HH and V + 3 * HH - 4 * xx > m + F(m * ii * (N - A), N * steps),
            "curvature range",
        )
        v = c.fc.count(box, [c.p - W, c.x - xx])
        c.require(
            v == c.fc.count(box, [c.p - W, c.x - xx], 100003),
            "curvature specialization",
        )
        counts.append(v)
    J = F(9 * PP, 7) - F(2, 7) * sum(
        F((2 * steps - 2 * ii + 1) * v, steps**2) for ii, v in enumerate(counts, 1)
    )
    K = 3 * PP - 2 * counts[-1]
    ell = round(Z / J)
    c.require(
        0 < ell <= m and ell * A < m * N and (m + ell) * N + 5 < c.BUDGET,
        "shifted orders",
    )
    return {"Z": Z, "surplus": S, "J": J, "K": K, "ell": ell, "m": m}


@cache
def shifted_mass(d, grade):
    x = c.mass(c.SPEC, d, 12, grade)
    c.require(x == c.mass(c.SPEC, d, 12, grade, 100003) > 0, "shifted mass")
    return x


def schedule(B, Q, L, source):
    Z, S, J, K, ell, m = (source[k] for k in ("Z", "surplus", "J", "K", "ell", "m"))
    U = max(0, G - S // L + 10000)
    c.require(S > (G - U) * L, "uniform comparison")
    out = [(0, int(U))]
    if U == 0:
        return out
    for _ in range(58):
        c.require(Q > 0, "positive variance price")
        pr = min(60000, int((B - U - 10000) * 10**7 // (N * Q)))
        if pr <= 0:
            return []
        var = F(pr, 10**7)
        T = (
            S
            + (int(N * ell * var) - A) * Z
            - N * (J * ell**2 * var / 2 + F(K * ell, 12))
        )
        new = max(0, G - T // L + 10000)
        if new >= U:
            return []
        c.require(
            0 < var < F(1, 144) and T > (G - new) * L and B - N * Q * var > U,
            "successive range",
        )
        out.append((pr, int(new)))
        U = new
        if U == 0:
            return out
    return []


EXCEPTIONS = {
    (8, (1,) * 16),
    (9, (1,) * 15),
    (12, (1,) * 8 + (2,) * 2),
    (12, (2,) * 3 + (3,) * 2),
}


def moment_checks(source):
    prices = c.moment_bank(True)
    rows = checks = 0
    groups = {}
    seen = set()
    least = 10**20
    for d in (22, 23, 24):
        info = {"patterns": 0, "states": 0, "sections": 0}
        for r in range(4, 13):
            for d0 in range(r, d + 1):
                for part in c.parts(d0 - r):
                    if d == 24 and (r, part) in EXCEPTIONS:
                        seen.add((r, part))
                        continue
                    states = c.data(r, part)
                    grade = max(3 * d, 3 * d0 + 2 * r)
                    L = shifted_mass(d, grade)
                    best = None
                    for rr in [r] + list(range(3, r)):
                        if any(
                            (c.BANDS[rr] + (0,) * 25)[h] > (c.BANDS[r] + (0,) * 25)[h]
                            for h in range(r + 1)
                        ):
                            continue
                        co = prices.get((rr, part)) or c.default(part, c.data(rr, part))
                        co = co.copy()
                        co[1] += (r - rr) * M
                        # Test on the ACTUAL states. There is no unverified transfer.
                        B, Q, tests = c.row(r, part, co, states)
                        seq = schedule(B - 3, Q, L, source)
                        if seq and (best is None or len(seq) < len(best[0])):
                            best = (seq, tests, B, Q)
                    c.require(best is not None, ("moment coverage", d, d0, r, part))
                    seq, tests, B, Q = best
                    c.require(seq[-1][1] == 0, "range coverage through zero")
                    rows += 1
                    checks += tests
                    info["patterns"] += 1
                    info["states"] += tests
                    info["sections"] = max(info["sections"], len(seq))
                    previous = seq[0][1]
                    for pr, new in seq[1:]:
                        least = min(
                            least, (B - 3 - N * Q * F(pr, 10**7) - previous) // 1
                        )
                        previous = new
        groups[d] = info
        print("PASS moment degree", d, info, flush=True)
    c.require(seen == EXCEPTIONS, "signed partition coverage")
    c.require((rows, checks) == (3504, 1049144), "complete moment census")
    return {
        "patterns": rows,
        "states": checks,
        "groups": groups,
        "least_moment_floor": int(least),
    }


@cache
def dimensions(W, V, cc, H, al, be, k):
    box = [(0, V), (0, W), (0, W), (0, W), (0, cc), (1, max(V, W, 1))]
    cuts = [c.t - V, c.p - W, al * c.t + be * c.x - H]
    return tuple(
        c.fc.count(box, cuts + [c.shift_variable - z], k) for z in (1, c.t, c.p)
    )


@cache
def local_rank(m, W, V, cc, H, al, be, k):
    return c.fc.rank(m, W, V, cc, ((al, be, H),), k)[2]


def signed_profile(q, grade, sp, al, be, k):
    m, W, V, cc, H = sp
    c.require(0 < 4 * cc <= W <= V < D + 1 - 2600 and H >= al * V, "signed source")
    c.require(m > 36 and m * N + 5 < c.BUDGET, "signed order")
    Z, T, U = dimensions(W, V, cc, H, al, be, k)
    Y, tt, uu = dimensions(W - 12, V - 24, cc - q, H - grade, al, be, k)
    R = local_rank(m, W, V, cc, H, al, be, k)
    rr = local_rank(m, W - 12, V - 24, cc - q, H - grade, al, be, k)
    z = rr - local_rank(m - 1, W - 12, V - 24, cc - q, H - grade, al, be, k)
    F0 = m * A * (Z - Y) - D * (T - tt) + U - uu + (24 * D - 12) * Y - N * (R - rr)
    return F0, Y, z


SIGNED_ROWS = [
    (
        8,
        (1,) * 16,
        (100000, 77826, 139988, 15514, 487000),
        3,
        2,
        range(88, 97),
        -1,
        [[33333333, 0, M]],
    ),
    (
        9,
        (1,) * 15,
        (100000, 78696, 137768, 15834, 485330),
        3,
        2,
        range(90, 95),
        -1,
        [[35714285, 0, M]],
    ),
    # Grade 95 is impossible. Grade 96 forces t=24,x=12, hence t+x=36.
    (
        9,
        (1,) * 15,
        (100000, 78856, 136588, 14794, 167671),
        1,
        1,
        (36,),
        -1,
        [[35714285, 0, M]],
    ),
    (
        12,
        (1,) * 8 + (2,) * 2,
        (100000, 77826, 139988, 15514, 487000),
        3,
        2,
        (96,),
        -1,
        [[63569831, 0, 635698310, 0, 0, M]],
    ),
    (
        12,
        (2,) * 3 + (3,) * 2,
        (100000, 77826, 139988, 15514, 487000),
        3,
        2,
        (96,),
        0,
        [
            [0, 224944085, 728603379, 0, 0, 364301689, M],
            [180931080, 0, 953547465, 1276275678, 0, 0, M],
        ],
    ),
]


def signed_checks():
    monomials = {(t, x) for t in range(25) for x in range(min(t, 12) + 1)}
    c.require(not any(3 * t + 2 * x == 95 for t, x in monomials), "missing grade 95")
    c.require(
        {t + x for t, x in monomials if 3 * t + 2 * x == 96} == {36}, "grade change"
    )
    results = []
    seen = set()
    count = 0
    for r, part, sp, al, be, grades, j, coeff in SIGNED_ROWS:
        c.require(r + sum(part) == 24, "full signed partition")
        seen.add((r, part))
        least = 10**20
        for q in (1, 2):
            for grade in grades:
                F0, Y, z = signed_profile(q, grade, sp, al, be, 101)
                c.require(
                    (F0, Y, z) == signed_profile(q, grade, sp, al, be, 100003),
                    "signed specializations",
                )
                for zero, co in enumerate(coeff):
                    bill, local = c.local_prices(r, part, j, zero, tuple(co))
                    c.require(
                        0 < M * z <= Y * co[-1] <= M * Y, "signed height allowance"
                    )
                    intercept = max(
                        0, max(c.ceil(F(M * z * g, Y)) - v for g, v in local.items())
                    )
                    gap = (M * F0 - Y * (bill + N * intercept)) // (M * Y)
                    c.require(
                        gap > 0, ("signed comparison", r, part, q, grade, zero, gap)
                    )
                    count += 1
                    least = min(least, gap)
        results.append(
            {
                "r": r,
                "partition": part,
                "support": sp,
                "tilt": (al, be),
                "grades": list(grades),
                "minimum_floor": int(least),
            }
        )
    c.require(seen == EXCEPTIONS and count == 36, "signed exception census")
    print("PASS signed comparisons", count, results, flush=True)
    return {"comparisons": count, "rows": results}


def literal_rank(m, W, V, cc, H, al, be):
    Z = T = U = R = 0
    for y, i, j, a, r in product(
        range(V + 1), range(W + 1), range(W // 2 + 1), range(W // 3 + 1), range(cc + 1)
    ):
        x = i + j + a + r
        tt = y + x
        p = i + 2 * j + 3 * a + 4 * r
        if tt > V or p > W or al * tt + be * x > H:
            continue
        Z += 1
        T += tt
        U += p
        best = 0
        for delta in range(1, 4 * y + 1):
            u = max((delta + 3) // 4, (delta - (cc - r) + 2) // 3)
            vv = max(0, (delta - i - u + 2) // 3, (delta - i - u - (cc - r) + 1) // 2)
            g = max(0, delta - i - j - (W - p))
            if (
                u <= y
                and al * tt + be * (x + u) <= H
                and g <= min(a, cc - r)
                and u + vv + g <= W - p
            ):
                best = delta
        R += max(0, m - y - best)
    return Z, T, U, R


def finite_tilt_controls():
    num = 0
    for al, be in ((1, 1), (3, 2)):
        for m, W, V, cc in product((2, 4), (3, 5), (2, 4), (0, 1)):
            for H in (al * V, al * V + be * (V // 2), al * V + be * V):
                ans = (
                    *dimensions(W, V, cc, H, al, be, 101),
                    local_rank(m, W, V, cc, H, al, be, 101),
                )
                c.require(
                    ans == literal_rank(m, W, V, cc, H, al, be),
                    "literal finite tilt count",
                )
                num += 1
    c.require(num == 96, "literal count census")
    return num


def full_check():
    with parameters():
        controls = finite_tilt_controls()
        source = source_check()
        moments = moment_checks(source)
        signed = signed_checks()
        costs = {}
        for d in (22, 23, 24):
            sections = max(1, moments["groups"][d]["sections"])
            V, W = c.SPEC[2], c.SPEC[1]
            c.require(sections * max(V, W) < D + 1 - 2600, "combined section degrees")
            cost = c.charge(d, 12, sections * V, sections * W) + 2 * d
            c.require(
                cost < c.REMAINING < c.BUDGET < c.P_BLS, "regular population charge"
            )
            costs[d] = cost
        return {
            "hits": A,
            "literal_tilt_controls": controls,
            "moments": moments,
            "signed": signed,
            "population_bounds": costs,
            "scope": "All six weight-twelve triples q=1,2 and d=22,23,24; not the other weights or a whole list theorem.",
        }


def main():
    p = argparse.ArgumentParser(description=__doc__, allow_abbrev=False)
    p.add_argument("--full", action="store_true")
    p.add_argument("--report")
    args = p.parse_args()
    report = {"bands": band_checks()}
    if args.full:
        report.update(full_check())
    else:
        report["scope"] = (
            "Exact local contact lemma only; not a production list theorem."
        )
    if args.report:
        Path(args.report).write_text(json.dumps(report, indent=2) + "\n")


if __name__ == "__main__":
    main()
