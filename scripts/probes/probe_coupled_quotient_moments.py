#!/usr/bin/env python3
"""Exact coupled quotient moments for the named-P2 quarter MCA bound.

The finite allocation supports a written geometric argument. The companion
Lean module proves the universal weighted clipping inequality, not MCA safety.
"""

# SPDX-License-Identifier: MIT OR Apache-2.0
import argparse
from fractions import Fraction
from random import Random
import probe_integer_head_occupancy as previous
from collections import Counter
from math import comb, isqrt
from probe_mca_uncovered import shape, cost
from functools import lru_cache

engine = previous.engine
N, P, D = engine.N, engine.P, engine.D
R, COMPANION, A, Q, B1, ALPHA = 228, 354, engine.A, engine.Q, engine.B1, 1557
engine.R, engine.COMPANION, engine.QUOTIENT = R, COMPANION, (500, 550)
MODE = "coarse"
PLANE_PARTS = 1
SCALE = 1000
up, conditioned, centered, biases, determinant = (
    engine.up,
    engine.conditioned,
    engine.centered,
    engine.biases,
    engine.determinant,
)
envelope = previous.envelope
cubic = engine.cubic
SLICES = 1
QUOTIENT_BANDS = {}
columns, rows = engine.columns, engine.rows


def quotient(b, stats):
    best_m = best_w = 0
    out = []
    for x in range(b * D, b * T, D):
        z = min(x + D - 1, b * T - 1)
        stats["weight intervals"] += 1
        k = max(isqrt(((x + z - b * D) * (b - 1)) // N), 1)
        assert 1 <= k <= b
        m = P
        ratio = 1000
        tests = []
        for r in engine.QUOTIENT:
            Z = r * T
            v = (Z - 1) // D
            assert v >= r >= b and v + b <= engine.ALPHA
            A = (v + 1) * Z - comb(v + 1, 2) * D - N * comb(r + 1, 2)
            assert A > 0
            for u in (v, K):
                assert v <= u <= K
                a = r - k
                base = rows(a, u)
                step = base - rows(a - 1, u)
                assert step > 0
                scaled_slack = []
                needs = []
                lower_ratios = []
                for W in (x, z):
                    need = (
                        columns(Z, u) - N * rows(r, u) - columns(Z - W, u) + N * base + step * k * N
                    )
                    needs.append(need)
                    moment = (2 * W - b * D) * (b - 1) + k * (k + 1) * N
                    scaled_slack.append(need * 2 * k - step * moment)
                    lower_ratios.append(need * 1000 // (step * W))
                tests.append((A, step, x, z, *needs))
                m = min(m, (-min(scaled_slack)) // (A * 2 * k))
                ratio = max(ratio, min(lower_ratios))
        if m >= b:
            stats["surviving intervals"] += 1
            out.append((x, z, m, ratio, tests))
            best_w = max(best_w, z)
            best_m = max(best_m, m)
            assert ratio >= engine.RATIO
    QUOTIENT_BANDS[b] = out
    return best_w, best_m


def configure(errors):
    global ERRORS, T, K, Y, Y1
    ERRORS = errors
    T = N - errors
    K = conditioned(T, D, T - 1, 0, COMPANION, 2)[0]

    def plane(order, slope, value):
        for y in range(value, 1000):
            col = sum(
                (y + 1 - j) * (order * T - D * j + i)
                for j in range(value + 1)
                for i in range(min(j, slope) + 1)
            )
            row = sum(
                (y + 1 - w) * min(order - k, min(w, slope) + 1 - max(0, w - k))
                for k in range(order)
                for w in range(k + slope + 1)
            )
            if col > N * row:
                return y
        raise AssertionError("no slope board")

    Y = plane(engine.ORDER, 2, A)
    Y1 = plane(engine.OTHER, Q, B1)
    for name in ("ERRORS", "T", "K", "Y", "Y1"):
        setattr(engine, name, globals()[name])
    engine.V_MAX = (R * T - 1) // D
    for cached in (graph, level, engine.extra_boards, engine.biases):
        cached.cache_clear()
    engine.ALPHA = ALPHA
    print("parameters", ERRORS, K, Y, Y1, ALPHA, flush=True)


@lru_cache(None)
def level(j, C, hmin):
    r = j - 1
    if r < 2:
        return 0
    for f in range(450, 330, -1):
        if SCALE * C <= f * N or f * N <= SCALE * D:
            continue
        u = min(r, max(0, r * f // SCALE))
        v = min(r, max(0, f * r * (C - D) // (f * N - SCALE * D)))
        delta = SCALE * (u + v + 1) - 2 * r * f
        if u >= v or delta <= 0:
            continue
        if (v - u) * delta * D >= f * (r * (r - 1) * (D - hmin) - 2 * v * r * C + v * (v + 1) * N):
            return f
    assert 67 * D > 33 * (N - C)
    return 330


def raw_split_plane(b, m, L, hmin, top, wmin):
    if b <= 96 or top < 330:
        yield b, m, 0
    elif hmin == 0:
        yield b, m, min(top, SCALE * (wmin - D) // ((b - 1) * (N - L)))
    else:
        first = b
        f0 = 0
        for f in sorted(set(range(240, top + 1, 5)) | {top}):
            threshold = 1 + up(f * (b - 1) * (N - L) - SCALE * (wmin - D), SCALE * hmin)
            assert (threshold - 1) * SCALE * hmin + SCALE * (wmin - D) >= f * (b - 1) * (N - L)
            if first < threshold:
                yield first, min(m, threshold - 1), f0
                first = threshold
            f0 = f
            if first > m:
                return
        yield first, m, f0


def split_plane(b, m, L, hmin, top, wmin):
    for lo, hi, f in raw_split_plane(b, m, L, hmin, top, wmin):
        for ii in range(PLANE_PARTS if MODE == "fine" else 1):
            parts = PLANE_PARTS if MODE == "fine" else 1
            a = lo + (hi - lo + 1) * ii // parts
            z = lo + (hi - lo + 1) * (ii + 1) // parts - 1
            if a <= z:
                yield a, z, f


def adjusted(b, w, q, c, y, t0, f, wmin, ratio):
    ell = f * (b - 1)
    den = 4 * (500 * b - ell - 1000)
    hs = []
    fs = []
    for W in (wmin, w):
        numer = 1000 * (2 * W - b * D) * (b - 1) + 250 * N * b * b - (b - 1) * ratio * W
        assert numer >= 0 and den > 0
        delta = up(1000 * numer, den)
        sum1 = (1000 * N * ell - 1000 * delta) // 1000000
        # Direct weighted deficit square: replace (l+1)R by (l+1)^2 R/h.
        # h=b/2; scale1000. Exact rational floor with integer numerator.
        sum2 = (ell * ratio * W * 500 * b - (ell + 1000) ** 2 * delta) // (1000000 * 500 * b)
        hs.append(2 * c * W + 2 * b * (t0 - c * D) + N - t0 - q * (ratio * W // 1000 + sum1))
        fs.append(2 * b * (y - c) * W + b * b * ((2 * c - y) * D - t0) - (y - q) * sum2)
    return max(hs), max(fs)


@lru_cache(None)
def graph(b, w, clipped=False, wmin=None, ratio=1980):
    if wmin is None:
        wmin = b * D
    assert b * D <= wmin <= w < b * T
    if b <= A:
        return [(3 * b * (2 * w - b * D) + N, 0)]
    out = []
    for k in (1, 2):
        c, y, t0, q = (
            A + 1 - k,
            (Y1 + 1 if b > engine.MIX else Y) + 1 - k,
            engine.ORDER * T + k - 1 - (k - 1) * D,
            engine.ORDER - k,
        )
        assert y > c > q > 0 and t0 >= c * D and y * D >= q * N and b * D > T
        H = max(
            2 * c * W + 2 * b * (t0 - c * D) + q * T + N - t0 - q * ((1000 + ratio) * W) // 1000
            for W in (wmin, w)
        )
        z = y - q
        u = min(z * w, max(z * wmin, T * (z + (y - c) * b)))
        F = up(
            T * (2 * b * (y - c) * u + b * b * ((2 * c - y) * D - t0) * z) - (u - T * z) ** 2, T * z
        )
        if clipped:
            H, F = adjusted(b, w, q, c, y, t0, clipped, wmin, ratio)
        if b > engine.MIX:
            H += engine.ORDER * T + 1
            F += b * b * (engine.ORDER * T + 1) + 2 * A * b * (w - b * D)
        out.append((H, F))
    return out


def auxiliary_weight_bands(b, w, h, C):
    for cut, s, v in engine.extra_boards(h, C):
        if cut >= w:
            continue
        lo = max(b * D, cut + 1)
        for i in range(SLICES):
            a = lo + (w - lo + 1) * i // SLICES
            z = lo + (w - lo + 1) * (i + 1) // SLICES - 1
            if a <= z:
                yield a, z, s, v
        w = cut
        if w < b * D:
            return
    lo = b * D
    for i in range(SLICES):
        a = lo + (w - lo + 1) * i // SLICES
        z = lo + (w - lo + 1) * (i + 1) // SLICES - 1
        if a <= z:
            yield a, z, None, None


def weight_bands(b, w, h, C):
    for lo, hi, ss, vv in auxiliary_weight_bands(b, w, h, C):
        if MODE == "coarse":
            yield lo, hi, ss, vv, P, engine.RATIO, []
            continue
        for qlo, qhi, mcap, ratio, tests in QUOTIENT_BANDS[b]:
            low, high = max(lo, qlo), min(hi, qhi)
            if low <= high:
                yield low, high, ss, vv, mcap, ratio, tests


@lru_cache(None)
def height_conditioned(t, d, C, h, r, u, hmin):
    def rows(s):
        return (
            N * cost(s, r)
            - h * C * (cost(s, r) - cost(s, r - u))
            + comb(h, 2) * (d - hmin) * u * u * (s + 1)
        )

    s, v = shape(r * t - h * u * d, d, r, rows)
    assert 0 <= hmin <= d and s >= v >= r >= h * u
    for w in range(h + 1):
        assert cost(s, r - u * w) <= cost(s, r) - w * (cost(s, r) - cost(s, r - u)) + comb(
            w, 2
        ) * u * u * (s + 1)
    assert sum((s + 1 - i) * (r * t - h * u * d - d * i) for i in range(v + 1)) > rows(s)
    return s, v


def centered(C, h, r, u, O, L, H, old, hmin=0):
    baseline = engine.centered(C, h, r, u, O, L, H, old)
    """Optimize k by the affine surplus, recheck by the original monomial sums."""
    W = r * T - h * u * D
    v = (W - 1) // D
    assert 0 <= H <= D and v >= r >= h * u
    M = comb(r + 1, 2)
    rows = N * M - h * C * (M - comb(r - u + 1, 2)) + comb(h, 2) * (D - hmin) * u**2
    gap = (v + 1) * W - comb(v + 1, 2) * D - rows
    bill = comb(v + 1, 2) * W - v * (v + 1) * (2 * v + 1) * D // 6
    m, rem = divmod(h * C, N - O)
    best, choice = old, None
    for k in range(v + 1):
        step = gap - comb(k + 1, 2) * H
        if step <= 0:
            break
        saving = (N - O - rem) * cubic(r - k - u * m) + rem * cubic(r - k - u * (m + 1))
        price = (
            bill
            + comb(k + 1, 2) * W
            - comb(k + 1, 3) * D
            - k * comb(k + 1, 2) * H
            - k * (rows - O * M)
            - O * cubic(r)
            - saving
        )
        s = max(v, price // step)
        if s < best:
            best, choice = s, k
    if choice is None:
        return baseline
    k = choice
    i = min(h - 2, m)
    den = comb(h - i, 2)

    def data(s):
        columns = sum(
            (s + 1 - max(v0, k)) * (W - v0 * D - max(k - v0, 0) * H) for v0 in range(v + 1)
        )
        uncovered = sum((s + 1 - z) * (r - z) for z in range(r))
        F = [(s + 1 - k) * comb(r - u * w + 1, 2) - cubic(r - u * w - k) for w in range(h + 1)]
        diff = F[i + 1] - F[i]
        c = F[h] - F[i] - (h - i) * diff
        a = (F[i] - i * diff) * den + c * comb(i + 1, 2)
        b = diff * den - c * i
        gaps = [
            (columns - o * uncovered) * den
            - ((N - o) * a + h * C * b + comb(h, 2) * (D - hmin) * c)
            for o in (L, O)
        ]
        return gaps, F, a, b, c

    gaps0, *_ = data(0)
    gaps1, *_ = data(1)
    steps = [z - x for x, z in zip(gaps0, gaps1)]
    if min(steps) <= 0:
        return baseline
    best = max(v, r, k, *(1 + (-x) // step for x, step in zip(gaps0, steps)))
    gaps, F, a, b, c = data(best)
    assert min(gaps) > 0 and den > 0 and c >= 0
    assert all(a + b * w + c * comb(w, 2) >= f * den for w, f in enumerate(F))
    assert all(
        F[w] == sum((best + 1 - max(z, k)) * (r - u * w - z) for z in range(r - u * w))
        for w in range(h + 1)
    )
    return min(best, baseline)


heights = previous.heights


def check_band(C, j, full, O, L, H, caps, stats, al=ALPHA, minimum_height=0):
    # Based on the variance allocation. Retain weight, plane and order
    # information through every graph or determinant comparison.
    h = min(j, 40)
    s, v = height_conditioned(T, D, C, h, R, 1, minimum_height)
    S, B = height_conditioned(T, D, C, h, COMPANION, 2, minimum_height)
    if H is not None:
        S = centered(C, h, COMPANION, 2, O, L, H, S, minimum_height)
        s = max(S, centered(C, h, R, 1, O, L, H, s, minimum_height))
    assert s >= S >= B >= v and P > max(2 * R * T * max(v, S), 2 * v * S, S * S)
    assert al >= max(25, B + v, ALPHA)
    J = min(j * (ERRORS + 1), N + (j - 1) * O - (0 if full or j < 3 else O // 2))
    aux = biases(L)
    if j >= 3:
        den = j * (j - 1)
        g = max(
            N
            - O
            - ERRORS
            - D
            - ((N - O) * i * (i + 1) - 2 * i * j * C + den * (D - minimum_height)) // den
            for i in range(1, j)
        )
        assert g > 0
    if j <= 3:
        flat = list(determinant(T, D, C, j, S, 22 if j == 2 else 26))
    top = level(j, C, minimum_height)
    fees = [0, K]
    for b in range(2, v + 1):
        w0, m0 = caps[b]
        m = min(m0, S)
        fee = max(K * b, Y * b + max(0, 2 * Q * b + B1 - al) * m)
        w = min(w0, R * T - h * D - 1)
        if m >= b:
            assert w >= b * D
            if j <= 2 or (j == 3 and b <= 35):
                for qlo, qhi, qcap, qratio, tests in QUOTIENT_BANDS[b]:
                    if qlo > w:
                        continue
                    mm = min(m, qcap)
                    for H1, E1 in graph(b, min(w, qhi), False, qlo, qratio):
                        for ml, mh, ga, Bc, Cc, u in flat:
                            if ml > mm or mh < b:
                                continue
                            rebate = 2 * ga if b > A and u * D >= ga else 0
                            slope = (Bc - rebate) * b + Cc + u * H1 - al * ga
                            for x in (max(b, ml), min(mm, mh)):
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
                for wmin, w1, s1, v1, mcap, ratio, tests in weight_bands(b, w, h, C):
                    u, vv = (None, None) if s1 is None else (s1 * b, v1 - al)
                    for l0, h0, clip in split_plane(b, min(m, mcap), L, minimum_height, top, wmin):
                        # Every failed quotient test retains its plane term A*m.
                        local_ratio = max(
                            ratio,
                            max(
                                (
                                    min(
                                        (AA * l0 + fx) * 1000 // (dd * xx),
                                        (AA * l0 + fz) * 1000 // (dd * zz),
                                    )
                                    for AA, dd, xx, zz, fx, fz in tests
                                ),
                                default=ratio,
                            ),
                        )
                        # Weakening to this value keeps the centered second moment nonnegative.
                        cap_ratio = min(
                            (
                                (1000 * (2 * ww - b * D) * (b - 1) + 250 * N * b * b)
                                // ((b - 1) * ww)
                            )
                            for ww in (wmin, w1)
                        )
                        local_ratio = min(local_ratio, cap_ratio)
                        for slope_index, (H1, E1) in enumerate(
                            graph(b, w1, clip, wmin, local_ratio)
                        ):
                            for low, hi, plane, val, price in lines:
                                if low > h0 or hi < l0:
                                    continue
                                slope = H1 + plane + ((4 if b <= A else 2) * b - al) * price
                                H2, E2 = graph(b, w1, False, wmin, local_ratio)[slope_index]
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


def certify_band(C, j, full, O, L, H, caps, stats, minimum_height=0, depth=0):
    global MODE, PLANE_PARTS
    if j >= 3 and minimum_height:
        feasible = N - engine.union(j, C, D - minimum_height)
        if feasible < O:
            stats["height restricted rectangles"] += 1
            O = feasible
        if O < L:
            stats["empty height rectangles"] += 1
            return (0, j, O, L, 0, 0, 0, 0, 0, ALPHA)
    MODE = "coarse"
    row = check_band(C, j, full, O, L, H, caps, stats, minimum_height=minimum_height)
    if row[0] <= 2 * N:
        return row
    MODE = "fine"
    for PLANE_PARTS in (1, 8):
        row = check_band(C, j, full, O, L, H, caps, stats, minimum_height=minimum_height)
        stats["refined rows"] += 1
        print("refined", PLANE_PARTS, full, j, O, L, minimum_height, H, row[0], flush=True)
        if row[0] <= 2 * N:
            return row
    # Subdivide closed integer rectangles; no parameter value is omitted.
    assert depth < 6, (row, minimum_height, H)
    if depth % 2 == 0 and H is not None and minimum_height < H:
        mid = (minimum_height + H) // 2
        boxes = ((O, L, mid, minimum_height), (O, L, H, mid + 1))
    else:
        assert L < O, (row, minimum_height, H)
        mid = (L + O) // 2
        boxes = ((mid, L, H, minimum_height), (O, mid + 1, H, minimum_height))
    stats["subdivided rows"] += 1
    return max(
        certify_band(C, j, full, o, l, h, caps, stats, minimum_height=z, depth=depth + 1)
        for o, l, h, z in boxes
    )


def small_head_band(C, j, full, O, L, H, caps, stats, minimum_height=0):
    """Keep the earlier valid orders in the determinant branch j <= 2."""
    global R, COMPANION, ALPHA
    assert j <= 2 and H is None and minimum_height == 0
    saved = (R, COMPANION, ALPHA, engine.ALPHA, engine.QUOTIENT)
    saved_bands = dict(QUOTIENT_BANDS)
    R, COMPANION, ALPHA, engine.ALPHA, engine.QUOTIENT = 204, 318, 2050, 2050, (422, 800)
    try:
        # The head richness K stays fixed at the new unconditioned cap.
        oldcaps = {b: quotient(b, Counter()) for b in range(2, (R * T - 1) // D + 1)}
        return check_band(C, j, full, O, L, H, oldcaps, stats, al=ALPHA, minimum_height=0)
    finally:
        R, COMPANION, ALPHA, engine.ALPHA, engine.QUOTIENT = saved
        QUOTIENT_BANDS.clear()
        QUOTIENT_BANDS.update(saved_bands)


def replay(full):
    """Full allocation, with bounded graph cache and progress reporting."""
    C = T - 1 - (0 if full else ERRORS // K)
    assert C > D and 3 * C > N + 2 * D and 6 * (T - D) >= N and C * C > N * D
    S0, B0 = conditioned(T, D, C, 0, COMPANION, 2)
    assert S0 <= K
    stats = Counter()
    caps = {b: quotient(b, stats) for b in range(2, engine.V_MAX + 1)}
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
                handler = small_head_band if j <= 2 else certify_band
                row = (*handler(C, j, full, O, L, hi, caps, stats, minimum_height=lo), lo, hi or 0)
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
    """Independent rational and direct monomial-sum checks; not an MCA proof."""
    global MODE, PLANE_PARTS
    rng = Random(2112)
    assert (N, D, P) == (1073741824, 268435455, 730750818665451459101842416358141509841924915201)
    count = 0
    for b in range(97, 458, 9):
        h = Fraction(b, 2)
        for f in (240, 330, 388, 450):
            ell = Fraction(f * (b - 1), 1000)
            a = ell + 1
            assert 0 < a < h
            for i in range(b + 1):
                lam = min(ell, max(i - 1, 0))
                assert (
                    a * a * (i - h) ** 2 - 4 * h * (h - a) * i * (a - i)
                    == ((2 * h - a) * i - a * h) ** 2
                )
                assert 4 * h * (h - a) * i * (ell - lam) <= a * a * (i - h) ** 2
                count += 1
    for _ in range(600):
        b = rng.randrange(97, 458)
        f = rng.randrange(240, 451)
        lo = rng.randrange(b * D, b * T)
        hi = rng.randrange(lo, b * T)
        cap = min(
            (1000 * (2 * W - b * D) * (b - 1) + 250 * N * b * b) // ((b - 1) * W) for W in (lo, hi)
        )
        ratio = min(rng.randrange(1980, 2001), cap)
        actual = rng.choice((1, 2))
        c = A + 1 - actual
        q = engine.ORDER - actual
        y = (Y1 + 1 if b > engine.MIX else Y) + 1 - actual
        t0 = engine.ORDER * T + actual - 1 - (actual - 1) * D
        ell = Fraction(f * (b - 1), 1000)
        h = Fraction(b, 2)
        a = ell + 1
        hs = []
        fs = []
        for W in (lo, hi):
            moment = (2 * W - b * D) * (b - 1)
            first = Fraction(ratio * W, 1000)
            raw = (moment + N * h * h - (2 * h - 1) * first) / (4 * (h - a))
            rounded = Fraction(-((-1000 * raw).__floor__()), 1000)
            sum1 = (N * ell - rounded).__floor__()
            sum2 = (ell * first - a * a * rounded / h).__floor__()
            hs.append(2 * c * W + 2 * b * (t0 - c * D) + N - t0 - q * (first.__floor__() + sum1))
            fs.append(2 * b * (y - c) * W + b * b * ((2 * c - y) * D - t0) - (y - q) * sum2)
        assert adjusted(b, hi, q, c, y, t0, f, lo, ratio) == (max(hs), max(fs))
        W = rng.randrange(lo, hi + 1)
        first = Fraction(ratio * W, 1000)
        raw = ((2 * W - b * D) * (b - 1) + N * h * h - (2 * h - 1) * first) / (4 * (h - a))
        H = 2 * c * W + 2 * b * (t0 - c * D) + N - t0 - q * (first + N * ell - raw)
        F = (
            2 * b * (y - c) * W
            + b * b * ((2 * c - y) * D - t0)
            - (y - q) * (ell * first - a * a * raw / h)
        )
        assert H <= max(hs) and F <= max(fs)
    stats = Counter()
    caps = {b: quotient(b, stats) for b in range(2, engine.V_MAX + 1)}
    for _ in range(600):
        b = rng.randrange(2, engine.V_MAX + 1)
        if not QUOTIENT_BANDS[b]:
            continue
        x, z, m, ratio, tests = rng.choice(QUOTIENT_BANDS[b])
        AA, delta, xx, zz, fx, fz = rng.choice(tests)
        assert (x, z) == (xx, zz) and AA > 0 and delta > 0 and m >= b
        W = rng.randrange(x, z + 1)
        ml = rng.randrange(b, m + 1)
        # Reconstruct the chosen test by direct monomial counts, not columns/rows.
        found = False
        for r in engine.QUOTIENT:
            Z = r * T
            v = (Z - 1) // D
            k = max(isqrt(((x + z - b * D) * (b - 1)) // N), 1)
            for u in (v, K):

                def direct_col(weight):
                    return sum(
                        (u + 1 - i) * max(0, weight - D * i)
                        for i in range(min(u, (weight - 1) // D) + 1)
                    )

                # Only two independent direct endpoint checks per sampled test.
                delt = sum(u + 1 - i for i in range(r - k))
                aval = (v + 1) * Z - comb(v + 1, 2) * D - N * comb(r + 1, 2)
                if (aval, delt) != (AA, delta):
                    continue
                base = sum((u + 1 - i) * (r - k - i) for i in range(r - k))
                ordinary = sum((u + 1 - i) * (r - i) for i in range(r))

                def need(weight):
                    return (
                        direct_col(Z)
                        - N * ordinary
                        - direct_col(Z - weight)
                        + N * base
                        + delt * k * N
                    )

                assert (need(x), need(z)) == (fx, fz)
                fw = need(W)
                assert (z - x) * fw >= (z - W) * fx + (W - x) * fz
                lower = min(
                    (AA * ml + fx) * 1000 // (delta * x), (AA * ml + fz) * 1000 // (delta * z)
                )
                assert lower * delta * W <= 1000 * (AA * ml + fw)
                found = True
                break
            if found:
                break
        assert found
    MODE = "fine"
    PLANE_PARTS = 8
    for _ in range(600):
        b = rng.randrange(2, engine.V_MAX + 1)
        w, m = caps[b]
        if not w:
            continue
        h = rng.randrange(3, 41)
        C = T - 1
        bands = list(weight_bands(b, w, h, C))
        assert all(b * D <= a <= z <= w and mc >= b for a, z, ss, vv, mc, ra, ts in bands)
        assert sum(z - a + 1 for a, z, *_ in bands) == sum(
            min(w, z) - a + 1 for a, z, *_ in QUOTIENT_BANDS[b] if a <= w
        )
        by_weight = sorted((a, z) for a, z, *_ in bands)
        assert all(z < a2 for (a, z), (a2, z2) in zip(by_weight, by_weight[1:]))
        lo = rng.choice((0, 100000, 650000, 1000000))
        L = rng.randrange(150000001)
        pieces = list(split_plane(b, m, L, lo, 388, b * D))
        assert pieces[0][0] == b and pieces[-1][1] == m
        assert all(a <= z for a, z, f in pieces)
        assert all(z + 1 == a2 for (a, z, f), (a2, z2, f2) in zip(pieces, pieces[1:]))
        for a, z, f in pieces:
            if f:
                assert (a - 1) * 1000 * lo + 1000 * (b * D - D) >= f * (b - 1) * (N - L)
    MODE = "coarse"
    print(
        "local",
        count,
        "weighted square checks; 600 rational graph checks; 600 direct quotient samples;",
        "600 weight/plane covers;",
        dict(stats),
        flush=True,
    )


def main():
    parser = argparse.ArgumentParser(description=__doc__, allow_abbrev=False)
    parser.add_argument("--local-only", action="store_true")
    args = parser.parse_args()
    if not __debug__:
        raise SystemExit("Run without -O: inherited assertions are load-bearing.")
    import resource, time

    resource.setrlimit(resource.RLIMIT_AS, (4 * 1024**3, 4 * 1024**3))
    start = time.monotonic()
    configure(536043000)
    local_checks()
    if args.local_only:
        print("LOCAL CHECKS ONLY; no operational bound certified", flush=True)
        return
    assert P // 2**128 == 2 * N
    engine.derivative(engine.ORDER, 2, A, Y)
    engine.derivative(engine.OTHER, Q, B1, Y1)
    peak = max(replay(True), replay(False))
    assert peak <= 2 * N
    print(
        "unrestricted WRITTEN first-failure floor",
        ERRORS + 1,
        "cap",
        peak,
        "margin",
        2 * N - peak,
        "seconds",
        time.monotonic() - start,
        "peak_KiB",
        resource.getrusage(resource.RUSAGE_SELF).ru_maxrss,
        flush=True,
    )


if __name__ == "__main__":
    main()
