#!/usr/bin/env python3
"""Exact integer-occupancy and adaptive-nef correction at P2 quarter rate.

The full allocation extends probe_mca_quarter_variance.py. Geometry remains
written mathematics; this program is its finite integer certificate, not a
Lean proof oracle. No floating-point arithmetic is used.
"""

# SPDX-License-Identifier: MIT OR Apache-2.0
import argparse
from collections import Counter
from fractions import Fraction
from functools import lru_cache
from itertools import product
from math import comb
from random import Random
import probe_mca_quarter_variance as engine

N, P, D = engine.N, engine.P, engine.D
ERRORS = 536030000
T, K, Y, Y1 = N - ERRORS, 68358, 205, 75
R, COMPANION = engine.R, engine.COMPANION
A, Q, B1, ALPHA = engine.A, engine.Q, engine.B1, engine.ALPHA
SCALE = 1000
ORIGINAL = {
    name: getattr(engine, name) for name in ("level", "split_plane", "adjusted", "check_band")
}
for name in ("ERRORS", "T", "K", "Y", "Y1"):
    setattr(engine, name, globals()[name])
engine.V_MAX = (R * T - 1) // D
up, conditioned = engine.up, engine.conditioned
centered, biases = engine.centered, engine.biases
determinant, graph = engine.determinant, engine.graph
weight_bands = engine.weight_bands


def check(condition, message):
    if not condition:
        raise AssertionError(message)


@lru_cache(None)
def level(j, C):
    r = j - 1
    if r < 2:
        return 0
    n, d = engine.N, engine.D
    for f in range(450, 330, -1):
        if SCALE * C <= f * n or f * n <= SCALE * d:
            continue
        u = min(r, max(0, r * f // SCALE))
        v = min(r, max(0, f * r * (C - d) // (f * n - SCALE * d)))
        if u >= v:
            continue
        delta = SCALE * (u + v + 1) - 2 * r * f
        if delta <= 0:
            continue
        if (v - u) * delta * d >= f * (r * (r - 1) * d - 2 * v * r * C + v * (v + 1) * n):
            return f
    assert 67 * d > 33 * (n - C)
    return 330


def split_plane(b, m, L, minimum_height, top):
    if b <= 96 or top < 330:
        yield b, m, 0
    elif minimum_height == 0:
        yield b, m, min(top, SCALE * engine.D // (engine.N - L))
    else:
        first = b
        f0 = 0
        for f in sorted(set(range(240, top + 1, 5)) | {top}):
            threshold = 1 + engine.up(
                (b - 1) * (f * (engine.N - L) - SCALE * engine.D), SCALE * minimum_height
            )
            assert (threshold - 1) * SCALE * minimum_height >= (b - 1) * (
                f * (engine.N - L) - SCALE * engine.D
            )
            if first < threshold:
                yield first, min(m, threshold - 1), f0
                first = threshold
            f0 = f
            if first > m:
                return
        yield first, m, f0


def adjusted(b, w, Q, c, y, t0, f):
    assert b > 96 and 0 < f < 500
    hs = []
    fs = []
    ell = f * (b - 1)
    den = 4 * (500 * b - ell - 1000)
    for W in (b * engine.D, w):
        numer = (
            1000 * (2 * W - b * engine.D) * (b - 1)
            + 250 * engine.N * b * b
            - (b - 1) * engine.RATIO * W
        )
        assert numer >= 0 and den > 0
        delta = engine.up(SCALE * numer, den)
        sum1 = (1000 * engine.N * ell - SCALE * delta) // (1000 * SCALE)
        sum2 = (ell * engine.RATIO * W - (ell + SCALE) * delta) // (1000 * SCALE)
        hs.append(
            2 * c * W
            + 2 * b * (t0 - c * engine.D)
            + engine.N
            - t0
            - Q * (engine.RATIO * W // 1000 + sum1)
        )
        fs.append(2 * b * (y - c) * W + b * b * ((2 * c - y) * engine.D - t0) - (y - Q) * sum2)
    return max(hs), max(fs)


def heights(j, H):
    if j < 3:
        yield 0, H
        return
    stops = (
        (0, 100000, 200000, 300000, 400000, 500000, 650000, 800000, 825000, 1000000, engine.D)
        if j <= 27
        else (0, 650000, engine.D)
    )
    for lo, hi in zip(stops, stops[1:]):
        if H is not None and lo > H:
            break
        yield lo, H if hi == engine.D else hi if H is None else min(H, hi)


def envelope(lines, lo, hi):
    candidates = {lo, hi}
    for i, (a, b) in enumerate(lines):
        for c, d in lines[i + 1 :]:
            if a != c:
                x = (d - b) // (a - c)
                candidates.update(max(lo, min(hi, t)) for t in (x, x + 1))
    return max(min(a * x + b for a, b in lines) for x in candidates)


def check_band(C, j, full, O, L, H, caps, stats, al=ALPHA, minimum_height=0):
    # Adapted from probe_mca_quarter_variance.check_band. The only price
    # change is the lower envelope of the old, clipped and resultant lines.
    h = min(j, 40)
    s, v = conditioned(T, D, C, h, R, 1)
    S, B = conditioned(T, D, C, h, COMPANION, 2)
    if H is not None:
        S = centered(C, h, COMPANION, 2, O, L, H, S)
        s = max(S, centered(C, h, R, 1, O, L, H, s))
    assert s >= S >= B >= v and P > max(2 * R * T * max(v, S), 2 * v * S, S * S)
    assert al >= max(25, B + v, ALPHA)
    J = min(j * (ERRORS + 1), N + (j - 1) * O - (0 if full or j < 3 else O // 2))
    aux = biases(L)
    if j >= 3:
        den = j * (j - 1)
        g = max(
            N - O - ERRORS - D - ((N - O) * i * (i + 1) - 2 * i * j * C + den * D) // den
            for i in range(1, j)
        )
        assert g > 0
    if j <= 3:
        flat = list(determinant(T, D, C, j, S, 22 if j == 2 else 26))
    top = level(j, C)
    fees = [0, K]
    for b in range(2, v + 1):
        w0, m0 = caps[b]
        m = min(m0, S)
        fee = max(K * b, Y * b + max(0, 2 * Q * b + B1 - al) * m)
        w = min(w0, R * T - h * D - 1)
        if m >= b:
            assert w >= b * D
            if j <= 2 or (j == 3 and b <= 35):
                for H1, E1 in graph(b, w):
                    for ml, mh, ga, Bc, Cc, u in flat:
                        if ml > m or mh < b:
                            continue
                        rebate = 2 * ga if b > A and u * D >= ga else 0
                        slope = (Bc - rebate) * b + Cc + u * H1 - al * ga
                        for x in (max(b, ml), min(m, mh)):
                            fee = max(fee, up(slope * x + u * E1, ga))
                            stats["determinant"] += 1
            else:
                bounds = sorted(
                    {b, m + 1} | {s2 + 1 for _, s2, v2 in aux if b <= s2 < m and b <= v2}
                )
                lines = []
                for low, hi in zip(bounds, bounds[1:]):
                    last = plane = val = 0
                    for cutoff, ss, vv in aux:
                        if b <= vv and low <= ss:
                            continue
                        assert last < cutoff
                        plane += (cutoff - last) * vv
                        val += (cutoff - last) * ss
                        last = cutoff
                    price = min(D, g + last)
                    lines.append((low, hi - 1, plane, val, price))
                for w1, s1, v1 in weight_bands(b, w, h, C):
                    u, vv = (None, None) if s1 is None else (s1 * b, v1 - al)
                    for l0, h0, clip in split_plane(b, m, L, minimum_height, top):
                        for slope_index, (H1, E1) in enumerate(graph(b, w1, clip)):
                            for low, hi, plane, val, price in lines:
                                if low > h0 or hi < l0:
                                    continue
                                slope = H1 + plane + ((4 if b <= A else 2) * b - al) * price
                                H2, E2 = graph(b, w1)[slope_index]
                                slope2 = H2 + plane + ((4 if b <= A else 2) * b - al) * price
                                candidates = [(slope, E1 + val * b), (slope2, E2 + val * b)]
                                if u is not None:
                                    candidates.append((price * vv, price * u))
                                fee = max(
                                    fee, up(envelope(candidates, max(low, l0), min(hi, h0)), price)
                                )
                                stats["transverse"] += 1
        else:
            assert w0 == 0 and m0 == 0
        fees.append(fee)
    dp = [0]
    for i in range(1, v + 1):
        dp.append(max(dp[i - b] + fees[b] for b in range(1, i + 1)))
    bill, used = max((cost + J + (s - S) * (B - i) + al * S, i) for i, cost in enumerate(dp))
    return bill, j, O, L, used, s, S, v, B, al


def replay(full):
    """Full allocation, with bounded graph cache and progress reporting."""
    C = T - 1 - (0 if full else ERRORS // K)
    assert C > D and 3 * C > N + 2 * D and 6 * (T - D) >= N and C * C > N * D
    S0, B0 = conditioned(T, D, C, 0, COMPANION, 2)
    assert S0 <= K
    stats = Counter()
    caps = {b: engine.quotient(b, stats) for b in range(2, engine.V_MAX + 1)}
    peak0 = ()
    for j in range(3 if full else 0, B0 + 1):
        O = N - engine.union(j, C, D)
        if O < 0:
            continue
        stats["heads"] += 1
        for oh, L, H in engine.bands(j, C, O):
            assert O == oh and 0 <= L <= O
            stats["bands"] += 1
            for lo, hi in heights(j, H):
                row = (
                    *check_band(C, j, full, O, L, hi, caps, stats, minimum_height=lo),
                    lo,
                    hi or 0,
                )
                stats["height tests"] += 1
                assert row[0] <= 2 * N, row
                peak0 = max(peak0, row)
            O = L - 1
        assert O == -1
        graph.cache_clear()
        if j % 25 == 0:
            print("allocation progress", full, j, "peak", peak0[0], flush=True)
    print("full", full, "unconditioned", S0, B0, dict(stats), "peak", peak0, flush=True)
    return peak0[0]


def local_checks():
    """Independent rational, direct-enumeration and sharp-boundary controls."""
    check(
        (N, D, P) == (1073741824, 268435455, 730750818665451459101842416358141509841924915201),
        "literal P2 parameters",
    )
    count = 0
    for w, u, v in product(range(-3, 10), range(-2, 7), range(-2, 7)):
        for y in (Fraction(0), Fraction(1, 7), Fraction(1, 2), Fraction(1)):
            lhs = (w - v) * (w - v - 1) + (v - u) * (2 * w - u - v - 1) * y
            rhs = (1 - y) * (w - v) * (w - v - 1) + y * (w - u) * (w - u - 1)
            check(lhs == rhs and lhs >= 0, "integer weighted quadratic")
            count += 1
    check(
        Fraction(-1, 4)
        == (Fraction(1, 2) - 2) * (Fraction(1, 2) - 3) + 2 * (2 * Fraction(1, 2) - 3),
        "noninteger boundary",
    )
    # A sharp fractional four-atom distribution at the actual new core size.
    # Every atom is nonnegative; all moments and the weighted threshold agree.
    r, u, v, C = 4, 1, 3, T - 1
    boundary = Fraction(
        (v - u) * (u + v + 1) * D,
        2 * D * r * (v - u) + r * (r - 1) * D - 2 * v * r * C + v * (v + 1) * N,
    )
    atoms = tuple(Fraction(a, 5) for a in (2127301776, 1620703662, 1097287368, 523416314))
    check(all(a > 0 for a in atoms), "positive sharpness atoms")
    check(sum(atoms) == N, "sharpness total")
    check(sum(w * a for w, a in zip((1, 2, 3, 4), atoms)) == r * C, "sharpness mean")
    check(
        sum(w * (w - 1) * a for w, a in zip((1, 2, 3, 4), atoms)) == r * (r - 1) * D,
        "sharpness second factorial moment",
    )
    check(
        atoms[0] + atoms[1] == D / boundary and atoms[0] + 2 * atoms[1] == r * D,
        "sharpness mass and weighted sum",
    )
    check(boundary == Fraction(447392425, 1249335146), "exact maximal moment correction")
    per_subset = tuple(60 * a / comb(4, w) for w, a in enumerate(atoms, 1))
    check(all(a.denominator == 1 for a in per_subset), "integral symmetric realization")
    check(
        sum(comb(3, w - 1) * a for w, a in enumerate(per_subset, 1)) == 60 * C,
        "realized individual core sizes",
    )
    check(
        sum((comb(2, w - 2) if w >= 2 else 0) * a for w, a in enumerate(per_subset, 1)) == 60 * D,
        "realized pair overlaps",
    )
    f = Fraction(level(5, C), SCALE)
    variance = N * (r * C + r * (r - 1) * D) - (r * C) ** 2
    check(f == Fraction(179, 500), "five-head integer correction")
    check(D * r * r * (C - f * N) ** 2 < (f * N - D) * variance, "continuous test fails here")
    # The exact exclusion certificate, checked without the optimizer's choice formula.
    level_count = 0
    for C in (T - 1, T - 1 - ERRORS // K):
        for j in range(3, 639):
            r = j - 1
            f = Fraction(level(j, C), SCALE)
            if f <= Fraction(33, 100):
                check(f * (N - C + D) < D, "elementary forcing certificate")
                continue
            u = r * f.numerator // f.denominator
            v = min(r, (f * r * (C - D) // (f * N - D)))
            delta = u + v + 1 - 2 * r * f
            check(0 <= u < v <= r and delta > 0, "integer level domain")
            check(
                (v - u) * delta * D >= f * (r * (r - 1) * D - 2 * v * r * C + v * (v + 1) * N),
                "integer level certificate",
            )
            for w in range(r + 1):
                check(
                    (w - u) * (w - u - 1) >= 0 and (w - v) * (w - v - 1) >= 0,
                    "all occupancy endpoints",
                )
            level_count += 1
    # Independent exhaustive comparison for maxima of lower affine envelopes.
    rng = Random(2110)
    for _ in range(2000):
        lo = rng.randrange(-10, 10)
        hi = lo + rng.randrange(0, 25)
        lines = [(rng.randrange(-20, 21), rng.randrange(-100, 101)) for _ in range(3)]
        check(
            envelope(lines, lo, hi)
            == max(min(a * x + b for a, b in lines) for x in range(lo, hi + 1)),
            "lower envelope brute force",
        )
    # Re-derive the clipped charge with rational arithmetic and independent rounding.
    for _ in range(500):
        b = rng.randrange(97, 409)
        w = rng.randrange(b * D, b * T)
        f = rng.randrange(240, 451)
        actual = rng.choice((1, 2))
        c = A + 1 - actual
        q = engine.ORDER - actual
        y = (Y1 + 1 if b > engine.MIX else Y) + 1 - actual
        t0 = engine.ORDER * T + actual - 1 - (actual - 1) * D
        ell = Fraction(f * (b - 1), SCALE)
        kappa = Fraction(engine.RATIO, 1000)
        hs = []
        fs = []
        for W in (b * D, w):
            raw = Fraction(
                (2 * W - b * D) * (b - 1) + Fraction(N * b * b, 4) - (b - 1) * kappa * W,
                4 * (Fraction(b, 2) - ell - 1),
            )
            rounded = Fraction(-((-raw * 1000).__floor__()), 1000)
            a = (N * ell - rounded).__floor__()
            c2 = (ell * kappa * W - (ell + 1) * rounded).__floor__()
            hs.append(2 * c * W + 2 * b * (t0 - c * D) + N - t0 - q * ((kappa * W).__floor__() + a))
            fs.append(2 * b * (y - c) * W + b * b * ((2 * c - y) * D - t0) - (y - q) * c2)
        check(adjusted(b, w, q, c, y, t0, f) == (max(hs), max(fs)), "rational clipped charge")
    # Every generated plane interval covers its endpoints and supplies nefness.
    for _ in range(1000):
        b = rng.randrange(97, 409)
        m = rng.randrange(b, 100001)
        L = rng.randrange(0, 150000001)
        hmin = rng.choice((0, 100000, 400000, 650000, 1000000))
        top = rng.randrange(330, 451)
        intervals = list(split_plane(b, m, L, hmin, top))
        check(intervals[0][0] == b and intervals[-1][1] == m, "plane coverage ends")
        for i, (lo, hi, f) in enumerate(intervals):
            check(lo <= hi and (i == 0 or intervals[i - 1][1] + 1 == lo), "plane partition")
            if f:
                check(
                    f <= top and (lo - 1) * SCALE * hmin >= (b - 1) * (f * (N - L) - SCALE * D),
                    "every correction has nef certificate",
                )
    # Restore the previous correction strategy on one complete failing row.
    caps = {b: engine.quotient(b, Counter()) for b in range(2, engine.V_MAX + 1)}
    args = (T - 1, 9, True, 104346899, 102546900, 499999, caps, Counter())
    hooks = ("level", "split_plane", "adjusted")
    try:
        for name in hooks:
            setattr(engine, name, ORIGINAL[name])
        graph.cache_clear()
        before = ORIGINAL["check_band"](*args, minimum_height=400000)[0]
    finally:
        for name in hooks:
            setattr(engine, name, globals()[name])
        graph.cache_clear()
    after = check_band(*args, minimum_height=400000)[0]
    check(before == 2148469434 > 2 * N and after == 2131386571 < 2 * N, "full price control")
    print("old/new complete nine-head row:", before, after, flush=True)
    # Compare occupancy corrections on the full replay's binding row.
    args = (T - 1, 11, True, 82728474, 82361809, 1099999, caps, Counter())
    integer = check_band(*args, minimum_height=1000000)[0]

    def continuous_level(j, C):
        r = j - 1
        variance = N * (r * C + r * (r - 1) * D) - (r * C) ** 2
        for f in range(450, 330, -1):
            if SCALE * C <= f * N or f * N <= SCALE * D:
                continue
            if D * r * r * (SCALE * C - f * N) ** 2 >= SCALE * (f * N - SCALE * D) * variance:
                return f
        return 330

    saved_level = level
    try:
        globals()["level"] = continuous_level
        continuous = check_band(*args, minimum_height=1000000)[0]
        globals()["level"] = lambda j, C: 10 * ORIGINAL["level"](j, C)
        percent = check_band(*args, minimum_height=1000000)[0]
    finally:
        globals()["level"] = saved_level
    check(
        (integer, continuous, percent) == (2143679119, 2144324500, 2145951554),
        "integer/continuous/percent corrections at binding row",
    )
    print("binding-row integer/continuous/percent:", integer, continuous, percent, flush=True)
    print(
        "local controls:",
        count,
        "weighted identities;",
        level_count,
        "production head certificates; 2000 envelopes; 500 rational charges;",
        "1000 complete plane partitions; sharp four-atom boundary",
        flush=True,
    )


# Only the imported module's in-memory numerical hooks change. No source or
# build configuration is edited. Its unchanged guards and allocation remain.
engine.level = level
engine.split_plane = split_plane
engine.adjusted = adjusted
engine.heights = heights
engine.check_band = check_band


def boundary_check():
    """Replay one failure of these parameters, not a bad received word."""
    global ERRORS, T, K, Y, Y1
    ERRORS, T, K, Y, Y1 = 536040000, N - 536040000, 70020, 205, 76
    for name in ("ERRORS", "T", "K", "Y", "Y1"):
        setattr(engine, name, globals()[name])
    engine.V_MAX = (R * T - 1) // D
    for cached in (graph, level, engine.extra_boards, engine.biases):
        cached.cache_clear()
    engine.derivative(engine.ORDER, 2, A, Y)
    engine.derivative(engine.OTHER, Q, B1, Y1)
    check(conditioned(T, D, T - 1, 0, COMPANION, 2)[0] == K, "boundary companion")
    caps = {b: engine.quotient(b, Counter()) for b in range(2, engine.V_MAX + 1)}
    row = check_band(
        T - 1, 9, True, 104382899, 102582900, 499999, caps, Counter(), minimum_height=400000
    )
    check(row[0] == 2151226467 > 2 * N, "boundary bill")
    print("PARAMETER CERTIFICATE FAILS; no MCA counterexample:", ERRORS, row, flush=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__, allow_abbrev=False)
    parser.add_argument(
        "--local-only",
        action="store_true",
        help="local algebra and arithmetic controls; no threshold claim",
    )
    parser.add_argument(
        "--boundary-only",
        action="store_true",
        help="replay a failing parameter row, not an MCA witness",
    )
    args = parser.parse_args()
    if args.local_only and args.boundary_only:
        parser.error("choose one local mode")
    if not __debug__:
        raise SystemExit("Run without -O: the inherited certificate uses assertions.")
    import resource

    resource.setrlimit(resource.RLIMIT_AS, (4 * 1024**3, 4 * 1024**3))
    if args.boundary_only:
        boundary_check()
        return
    local_checks()
    if args.local_only:
        print("LOCAL CHECKS ONLY; full allocation was not run", flush=True)
        return
    engine.derivative(engine.ORDER, 2, A, Y)
    engine.derivative(engine.OTHER, Q, B1, Y1)
    check(P // 2**128 == 2 * N, "literal named-P2 budget")
    check(conditioned(T, D, T - 1, 0, COMPANION, 2)[0] == K, "unconditioned companion cap")
    peak = max(replay(True), replay(False))
    check(peak <= 2 * N, "complete allocation budget")
    print(
        "unrestricted WRITTEN first-failure floor",
        ERRORS + 1,
        "cap",
        peak,
        "budget",
        2 * N,
        "margin",
        2 * N - peak,
        flush=True,
    )


if __name__ == "__main__":
    main()
