#!/usr/bin/env python3
"""Integer certificate for covered-hit charges in second-prime MCA.

Use --rate 2 or --rate 4. --local-only checks selected bands, including
the tightest reported bill, but omits the full allocation.
Full mode covers all possible numbers of rich heads, all uncovered-site
counts and all primitive direction degrees. This verifies the numerical
allocation in the written argument, assuming the cited surface estimates.
"""
# SPDX-License-Identifier: MIT OR Apache-2.0

from argparse import ArgumentParser
from collections import Counter
from functools import cache
from itertools import product
from math import comb, isqrt
from multiprocessing import get_context

N = 1 << 30
P = N * ((1 << 129) + 13) + 1
LIMIT = P >> 128
STEPS = (575, 600, 607)
HALF_SLOPES = (11, 2, 15, 430)


def initialize(rate=4, small=False):
    """Set one rate in a fresh process. Half rate has a separate tiny-head case."""
    global old, engine, RATE, D, ERRORS, T, K, ALPHA, PRIMARY, COMPANION, ORDERS, SLOPES, V_MAX
    import probe_integer_head_occupancy as old

    engine = old.engine
    RATE = rate
    assert RATE in (2, 4) and (not small or RATE == 2)
    D = N // RATE - 1
    if RATE == 4:
        ERRORS, K, ALPHA = 536080000, 11000, 2090
        PRIMARY, COMPANION = 235, 360
        ORDERS = 471, 808
        SLOPES = (7, 2, 14, 208), (10, 4, 20, 63)
        engine.CUTS = tuple(range(PRIMARY - 2, 143, -2))
        assert engine.graph is not halfgraph
    else:
        import probe_mca_nef_alternative as half

        ERRORS, K = 314070000, 35000
        SLOPES = (10, 2, 14, 1500), (17, 5, 24, 110)
        if small:
            PRIMARY, COMPANION, ALPHA = 298, 463, 2600
            ORDERS = 475, 1490
            engine.CUTS = tuple(range(320, 208, -1))
        else:
            PRIMARY, COMPANION, ALPHA = 318, 545, 2160
            ORDERS = 450, 1209
            engine.CUTS = tuple(range(PRIMARY - 2, 205, -4))
        half.T, half.D, half.E, half.K = N - ERRORS, D, ERRORS, K
        engine.D = D
        engine.graph = halfgraph
        engine.biases = cache(half.thresholds)
    T = N - ERRORS
    V_MAX = (PRIMARY * T - 1) // D
    assert (engine.N, engine.P, engine.D) == (N, P, D)
    assert LIMIT == 2 * N
    engine.T, engine.ERRORS, engine.K = T, ERRORS, K
    engine.R, engine.COMPANION, engine.V_MAX = PRIMARY, COMPANION, V_MAX
    engine.ORDER, q, engine.A, engine.Y = SLOPES[0]
    engine.OTHER, engine.Q, engine.B1, engine.Y1 = SLOPES[1]
    assert q == 2 and engine.Y >= engine.Y1
    engine.MIX = engine.Q * engine.A + q * engine.B1
    for fn in (engine.graph, engine.extra_boards, engine.biases, old.level, intervals):
        fn.cache_clear()


def covered_cap(C, j, L, low):
    """Return a valid upper bound on selected covered hits and its two roots."""
    best = T, 0, 0
    slots = N - L
    mid = j * C // slots
    for v in range(max(1, mid - 1), min(j, mid + 4) + 1):
        cost = j * (j - 1) * (D - low) - 2 * v * j * C + v * (v + 1) * slots
        for u in range(max(0, v - 5), v):
            den = (v - u) * (u + v + 1)
            best = min(best, ((cost + 2 * (v - u) * j * D) // den, u, v))
    return best


def correction(C, j, L, low):
    """Price a curve outside r heads, keeping the zero-occupancy contribution."""
    r = j - 1
    assert 67 * D > 33 * (N - C)
    if j < (2 if RATE == 2 else 3):
        return 0
    top = 555 if RATE == 2 else 330
    assert (1000 - top) * D > top * (N - C)
    for v in range(max(1, r // 2 - 3), min(r, r // 2 + 8) + 1):
        cost = r * (r - 1) * (D - low) - 2 * v * r * C + v * (v + 1) * N
        for u in range(max(0, v - 9), v):
            M = (v - u) * (u + v + 1)
            R = 2 * (v - u) * r
            A = cost - u * (u + 1) * L
            if A + R * D <= 0:
                continue
            f = min(647 if RATE == 2 else 458, 1000 * M * D // (A + R * D), (1000 * M - 1) // R)
            if f > top:
                assert 0 <= u < v and f * R < 1000 * M
                assert f * A <= (1000 * M - f * R) * D
                top = f
    return top


def board(C, h, low, high, r, drop, O, L):
    """Propose the moving-center parameters, then verify the original sums.

    The sum of the cubic savings at two adjacent occupancies on N-O slots
    proposes the plane cap. The proof uses a pointwise quadratic majorant
    and explicit column and row counts. No monotonicity of the proposal is
    required.
    """
    W = r * T - h * drop * D
    v = (W - 1) // D
    assert v >= r >= h * drop and h >= 3 and 0 <= low <= high <= D
    M = comb(r + 1, 2)
    pairs = comb(h, 2) * (D - low)
    cost = N * M - h * C * (M - comb(r - drop + 1, 2)) + pairs * drop**2
    gap = (v + 1) * W - comb(v + 1, 2) * D - cost
    bill = comb(v + 1, 2) * W - v * (v + 1) * (2 * v + 1) * D // 6
    assert gap > 0 and N - O >= C
    mid, rem = divmod(h * C, N - O)
    cubic = engine.cubic
    choices = []
    for k in range(v + 1):
        step = gap - comb(k + 1, 2) * high
        if step <= 0:
            break
        saved = (N - O - rem) * cubic(r - k - drop * mid)
        saved += rem * cubic(r - k - drop * (mid + 1))
        price = (
            bill
            + comb(k + 1, 2) * (W - k * high)
            - cubic(k) * D
            - k * (cost - O * M)
            - O * cubic(r)
            - saved
        )
        choices.append((max(v, price // step), k))
    s, k = min(choices)
    for trial in range(2):
        cols = sum((s + 1 - max(i, k)) * (W - i * D - max(k - i, 0) * high) for i in range(v + 1))
        free = sum((s + 1 - i) * (r - i) for i in range(r))
        F = [
            sum((s + 1 - max(i, k)) * (r - drop * w - i) for i in range(r - drop * w))
            for w in range(h + 1)
        ]
        i = min(h - 2, mid)
        diff = F[i + 1] - F[i]
        den = comb(h - i, 2)
        c = F[h] - F[i] - (h - i) * diff
        a = (F[i] - i * diff) * den + c * comb(i + 1, 2)
        b = diff * den - c * i
        assert den > 0 and c >= 0
        assert all(a + b * w + c * comb(w, 2) >= den * F[w] for w in range(h + 1))
        deficit = max((N - o) * a + h * C * b + pairs * c - (cols - o * free) * den for o in (L, O))
        if deficit < 0:
            return s, v
        # The estimated cubic saving serves only to propose a cap. Raising
        # the cap by one increases the verified surplus by this step.
        step = gap - comb(k + 1, 2) * high
        assert step > 0
        s += deficit // (step * den) + 1
    raise AssertionError(("row surplus", C, h, low, high, r, drop, O, L, deficit))


def increment(b):
    """A separate quotient price for each value degree."""
    if RATE == 2:
        return 135000 if b >= 210 else 90000 if b >= 100 else 40000
    return 155000 if b >= 235 else 40000 if b >= 110 else 10000 if b >= 45 else K


@cache
def intervals(b):
    """Keep the actual plane cap at every surviving quotient weight interval."""
    out = []
    paid = increment(b)
    for x in range(b * D, b * T, D):
        z = min(x + D - 1, b * T - 1)
        k = max(1, isqrt((x + z - b * D) * (b - 1) // N))
        assert 1 <= k <= b
        cap, ratio = P, 1000
        for r in ORDERS:
            Z = r * T
            v = (Z - 1) // D
            A = (v + 1) * Z - D * comb(v + 1, 2) - N * comb(r + 1, 2)
            assert A > 0 and r > b and v + b <= ALPHA and r <= v <= paid
            for u in (v, paid):
                base = engine.rows(r - k, u)
                delta = base - engine.rows(r - k - 1, u)
                assert delta > 0
                start = engine.columns(Z, u) - N * engine.rows(r, u) + N * (base + k * delta)
                caps, ratios = [], []
                for W in (x, z):
                    F = start - engine.columns(Z - W, u)
                    moment = (2 * W - b * D) * (b - 1) + k * (k + 1) * N
                    caps.append((delta * moment - 2 * k * F) // (2 * k * A))
                    ratios.append(1000 * F // (delta * W))
                cap = min(cap, max(caps))
                ratio = max(ratio, min(ratios))
            if cap < b:
                break
        if cap >= b:
            out.append((x, z, cap, ratio))
    return tuple(out)


def grouped(b, w, h, C, m, fine):
    """Intersect each resultant band with the surviving quotient intervals."""
    lower = b * D
    rows = intervals(b)
    for cut, s1, v1 in (*engine.extra_boards(h, C), (lower - 1, None, None)):
        if cut >= w:
            continue
        if fine and ((RATE == 4 and h <= 2) or 230 <= b <= 390):
            for x, z, cap, _ in rows:
                if x <= w and z > cut:
                    yield min(z, w), s1, v1, min(cap, m)
        else:
            yield w, s1, v1, m
        w = cut
        if w < lower:
            return
    raise AssertionError("incomplete weight partition")


def prices(b, m, gap, aux):
    """Compute the telescoping miss prices on each plane interval."""
    marks = sorted({b, m + 1} | {s + 1 for _, s, v in aux if b <= s < m and b <= v})
    for lo, end in zip(marks, marks[1:]):
        last = plane = value = 0
        for cutoff, s, v in aux:
            if b <= v and lo <= s:
                continue
            assert last < cutoff
            plane += (cutoff - last) * v
            value += (cutoff - last) * s
            last = cutoff
        yield lo, end - 1, plane, value, min(D, gap + last)


def check_band(C, j, full, O, L, low, high, fine=False, *, trim=True, pay=True):
    """Combine the affine charges of the cited graph and resultant arguments."""
    h = min(j, 40)
    if j < 3:
        s, v = engine.conditioned(T, D, C, h, PRIMARY, 1)
        S, B = engine.conditioned(T, D, C, h, COMPANION, 2)
    else:
        s, v = board(C, h, low, high, PRIMARY, 1, O, L)
        S, B = board(C, h, low, high, COMPANION, 2, O, L)
    s = max(s, S)
    assert s >= S >= B >= v and P > max(2 * PRIMARY * T * max(v, S), 2 * v * S, S * S)
    assert ALPHA >= max(25, B + v)
    J = min(j * (ERRORS + 1), N + (j - 1) * O - (0 if full or j < 3 else O // 2))
    aux = engine.biases(L)
    lost = 0
    if j >= (2 if RATE == 2 else 3):
        den = j * (j - 1)
        gap = max(
            T - O - D - ((N - O) * i * (i + 1) - 2 * i * j * C + den * D) // den for i in range(1, j)
        )
        # The actual degree is bounded both by the occupancy inequality
        # at the actual uncovered count and by this cell's right endpoint.
        gap = max(gap, T - O - D - high)
        assert gap > 0
        if pay:
            lost = T - covered_cap(C, j, L, low)[0]
            assert 0 <= lost <= T
    if RATE == 2 and j <= 1:
        flat = list(engine.determinant(T, D, C, j, S, 24 if j == 0 else 1))
    elif RATE == 4 and j <= 3:
        flat = list(engine.determinant(T, D, C, j, S, 20 if j == 2 else 26))
    top = correction(C, j, L if trim else 0, low if trim else 0)
    fees = [0, max(0, K - ALPHA)]
    for b in range(2, v + 1):
        data = intervals(b)
        fee = increment(b) * b
        if not data:
            fees.append(fee)
            continue
        # This is constant for each b across all calls in this process.
        engine.RATIO = min(1415 if RATE == 2 else 2001, min(q for _, _, _, q in data))
        m = min(S, max(cap for _, _, cap, _ in data))
        w = min(data[-1][1], PRIMARY * T - h * D - 1)
        assert m >= b and w >= b * D
        fee = max(fee, engine.Y * b + max(0, 2 * engine.Q * b + engine.B1 - ALPHA) * m)
        if (RATE == 2 and j <= 1) or (RATE == 4 and j <= 2):
            for weight, s1, v1, upper in grouped(b, w, h, C, m, True):

                def price(coef, E, d, lo, hi):
                    lines = [(coef, E)]
                    if s1 is not None:
                        lines.append(((v1 - ALPHA) * d, s1 * b * d))
                    return engine.up(old.envelope(lines, lo, hi), d)

                fprev = 0
                if RATE == 2 and b > 250:
                    for new in STEPS:
                        for misslo, _, g in misses(new):
                            for H, E in engine.graph(b, weight, fprev):
                                for lo, hi, plane, value, pr in prices(
                                    b, upper, g, engine.biases(misslo)
                                ):
                                    coef = H + (2 * b - ALPHA) * pr + plane
                                    fee = max(fee, price(coef, E + value * b, pr, lo, hi))
                        fprev = new
                for H, E in engine.graph(b, weight, fprev):
                    for ml, mh, ga, Bc, Cc, u in flat:
                        if ml > upper or mh < b:
                            continue
                        rebate = 2 * ga if b > 15 and u * D >= ga else 0
                        slope = (Bc - rebate) * b + Cc + u * H - ALPHA * ga
                        fee = max(fee, price(slope, u * E, ga, max(b, ml), min(upper, mh)))
        elif RATE == 4 and j == 3 and b <= 35:
            bands = ((min(stop, w), min(cap, m)) for x, stop, cap, _ in data if x <= w)
            for weight, upper in bands if fine else ((w, m),):
                for H, E in engine.graph(b, weight):
                    for ml, mh, ga, Bc, Cc, u in flat:
                        if ml > upper or mh < b:
                            continue
                        rebate = 2 * ga if b > engine.A and u * D >= ga else 0
                        slope = (Bc - rebate) * b + Cc + u * H - ALPHA * ga
                        for x in (max(b, ml), min(upper, mh)):
                            fee = max(fee, engine.up(slope * x + u * E, ga))
        else:
            lines = tuple(prices(b, m, gap, aux))
            splits = tuple(old.split_plane(b, m, L, low, top))
            assert splits[0][0] == b and splits[-1][1] == m
            assert all(p[1] + 1 == q[0] for p, q in zip(splits, splits[1:]))
            for left, right, clip in splits:
                assert b <= left <= right <= m
                if clip:
                    assert clip <= top and (left - 1) * 1000 * low >= (
                        (b - 1) * (clip * (N - L) - 1000 * D)
                    )
            for w1, s1, v1, m1 in grouped(b, w, h, C, m, fine):
                direct = engine.graph(b, w1)
                for left, right, clip in splits:
                    if left > m1:
                        break
                    corrected = engine.graph(b, w1, clip)
                    assert len(corrected) == len(direct)
                    for lo, hi, plane, value, price in lines:
                        start, end = max(lo, left), min(hi, right, m1)
                        if start > end:
                            continue
                        paid = min(price, lost) * 2 * b
                        charge = (
                            plane
                            - paid
                            + ((4 if b <= (15 if RATE == 2 else engine.A) else 2) * b - ALPHA) * price
                        )
                        for first, second in zip(direct, corrected):
                            candidates = [(H + charge, E + value * b) for H, E in (first, second)]
                            if s1 is not None:
                                candidates.append((price * (v1 - ALPHA), price * s1 * b))
                            upper = old.envelope(candidates, start, end)
                            fee = max(fee, engine.up(upper, price))
        fees.append(fee)
    assert len(fees) == v + 1
    dp = [0]
    for i in range(1, v + 1):
        dp.append(max(dp[i - b] + fees[b] for b in range(1, i + 1)))
    bill, used = max((cost + J + (s - S) * (B - i) + ALPHA * S, i) for i, cost in enumerate(dp))
    return bill, j, full, O, L, low, high, fine, used, s, S, v, B, lost, top


def allocation(item):
    """Subdivide only if the coarser enclosing rectangle does not certify."""
    j, full, C = item
    maximum = N - engine.union(j, C, D)
    counts = Counter()
    peak = ()

    def cover(O, L, low, high):
        nonlocal peak
        assert low <= high <= D and 0 <= L <= O <= N
        O = min(O, N - engine.union(j, C, D - low))
        if O < L:
            counts["empty"] += 1
            return
        if RATE == 2 and j >= 2:
            high = min(high, height_cap(j, C, L))
            if high < low:
                counts["empty"] += 1
                return
        for fine in (False, True):
            counts["tests"] += 1
            row = check_band(C, j, full, O, L, low, high, fine)
            if row[0] <= LIMIT:
                counts["joint" if fine else "separate"] += 1
                peak = max(peak, row)
                return
        half = RATE == 2
        height_step = (3999 if j <= 7 else 15999) if half else 500
        if j >= (2 if half else 3) and high - low > height_step:
            mid = (
                (low + high) // 2
                if half and low >= 4000000
                else (low + min(high, low + (2000000 if half else 2500000))) // 2
            )
            cover(O, L, low, mid)
            cover(O, L, mid + 1, high)
        elif O - L > (99999 if half else 10000) and j >= (2 if half else 3):
            mid = (L + O) // 2
            cover(O, mid + 1, low, high)
            cover(mid, L, low, high)
        else:
            raise AssertionError(("parameter budget exceeded", row))

    bands = hbands if RATE == 2 else engine.bands
    for O, L, H in bands(j, C, maximum):
        assert maximum == O
        cover(O, L, 0, D if H is None else H)
        maximum = L - 1
        counts["bands"] += 1
    assert maximum == -1 and peak
    engine.graph.cache_clear()
    return peak, counts


def jobs():
    for full in (True, False):
        C = T - 1 - (0 if full else ERRORS // K)
        assert C > D and 3 * C > N + 2 * D and 6 * (T - D) >= N and C * C > N * D
        cap = N * (C - D) // (C * C - N * D)
        assert (cap + 1) * (C * C - N * D) > N * (C - D)
        for j in range(3 if full else (2 if RATE == 2 else 0), cap + 1):
            if engine.union(j, C, D) <= N:
                yield j, full, C


def replay(workers, small_peak):
    seq = sorted(jobs(), key=lambda x: (x[0] > 27, x[0] % 2 == 0, x[0]))
    peaks = {True: (), False: ()}
    totals = {True: Counter(), False: Counter()}
    # Spawn works on both Linux and macOS. Each worker owns its numerical hooks.
    with get_context("spawn").Pool(workers, initializer=initialize, initargs=(RATE, False)) as pool:
        for row, counts in pool.imap_unordered(allocation, seq):
            full = row[2]
            peaks[full] = max(peaks[full], row)
            totals[full].update(counts)
            totals[full]["heads"] += 1
    for full in (True, False):
        print("full", full, dict(sorted(totals[full].items())), "peak", peaks[full], flush=True)
    peak = max(small_peak, *(row[0] for row in peaks.values()))
    assert peak == (2147480933 if RATE == 2 else 2147483288) <= LIMIT
    assert sum(t["heads"] for t in totals.values()) == len(seq)
    print(
        "written safety",
        ERRORS,
        "first failure at least",
        ERRORS + 1,
        "maximum bill",
        peak,
        "remaining",
        LIMIT - peak,
    )


@cache
def halfgraph(b, w, f=0):
    """Half-rate graph with coupled weight endpoints in the clipped estimate."""
    assert RATE == 2 and b * D <= w < b * T
    if b <= 15:
        return [(3 * b * (2 * w - b * D) + N - 3 * (w - T) ** 2 // T, engine.up(b * (w - T) ** 2, T))]
    l, a, y = (10, 14, 111) if b > 118 else (11, 15, 430)
    ratio = engine.RATIO
    out = []
    for k in (1, 2):
        c, Y, t0, q = a + 1 - k, y + 1 - k, l * T + k - 1 - (k - 1) * D, l - k
        assert Y > c > q > 0 and t0 >= c * D and Y * D >= q * N and b * D > T
        H = max(
            2 * c * W + 2 * b * (t0 - c * D) + q * T + N - t0 - q * ((1000 + ratio) * W) // 1000
            for W in (b * D, w)
        )
        z = Y - q
        u = min(z * w, max(z * b * D, T * (z + (Y - c) * b)))
        F = engine.up(
            T * (2 * b * (Y - c) * u + b * b * ((2 * c - Y) * D - t0) * z) - (u - T * z) ** 2, T * z
        )
        if f:
            assert b > 96
            ell = f * (b - 1)
            h = 700 * b
            assert h > ell + 1000
            hh = []
            ff = []
            for W in (b * D, w):
                num = 10**6 * (2 * W - b * D) * (b - 1) + h * h * N - (2 * h - 1000) * ratio * W
                assert num >= 0
                delta = engine.up(num, 4 * (h - ell - 1000))
                hh.append(
                    2 * c * W
                    + 2 * b * (t0 - c * D)
                    + N
                    - t0
                    - q * (ratio * W + ell * N - delta) // 1000
                )
                ff.append(
                    2 * b * (Y - c) * W
                    + b * b * ((2 * c - Y) * D - t0)
                    - z * (ell * ratio * W - (ell + 1000) * delta) // 10**6
                )
            H, F = max(hh), max(ff)
        if b > 118:
            H += 10 * T + 1
            F += b * b * (10 * T + 1) + 28 * b * (w - b * D)
        out.append((H, F))
    return out


def height_cap(j, C, L):
    den = j * (j - 1)
    return min(((N - L) * i * (i + 1) - 2 * i * j * C + den * D) // den for i in range(1, j))


def hbands(j, C, O):
    if j < 40:
        for L in (
            90000000,
            86000000,
            82000000,
            78000000,
            74000000,
            68000000,
            60000000,
            55000000,
            *range(50000000, 0, -2500000),
            1000000,
        ):
            if L <= O:
                yield O, L, min(D, height_cap(j, C, L))
                O = L - 1
    yield O, 0, D


@cache
def misses(f):
    # M in [0,N - 1000*D/f] rational, U weighted trace. use closed bands
    tail = N - 1000 * D // f
    steps = [
        0,
        tail // 2,
        3 * tail // 4,
        7 * tail // 8,
        15 * tail // 16,
        31 * tail // 32,
        63 * tail // 64,
        tail,
    ]
    out = []
    for L, O in zip(steps, steps[1:]):
        g = T - O - ((N - O) * f + 999) // 1000
        assert g > 0
        out.append((L, O, g))
    return out


def tiny_heads():
    initialize(2, True)
    C = T - 1 - ERRORS // K
    rows = [check_band(C, j, False, N, 0, 0, D, True) for j in (0, 1)]
    for row in rows:
        print("tiny", row, flush=True)
    assert [row[0] for row in rows] == [2025052022, 2142041315]
    return max(row[0] for row in rows)


def controls():
    for scheme in SLOPES:
        engine.derivative(*scheme)
    tests = 0
    for v in range(1, 11):
        for w, u, U in product(range(12), range(v), range(1, 7)):
            for y in range(U + 1):
                val = U * (w - v) * (w - v - 1) + (v - u) * (2 * w - u - v - 1) * y
                assert val == (U - y) * (w - v) * (w - v - 1) + y * (w - u) * (w - u - 1)
                assert val >= (U * u * (u + 1) if w == 0 else 0)
                tests += 1
    assert tests == 17820
    survivors = sum(len(intervals(b)) for b in range(2, V_MAX + 1))

    count = len(list(jobs()))
    if RATE == 2:
        engine.derivative(*HALF_SLOPES)
        assert (survivors, count) == (5270, 750)
        bands = [
            (4, False, 54999999, 50000000, 0, 500000, False),
            (4, True, 67999999, 60000000, 23112090, 23115367, True),
        ]
    else:
        assert (survivors, count) == (9450, 699)
        bands = [
            (13, True, 71320671, 71158172, 656250, 699999, False),
            (11, True, 83736808, 83645142, 775000, 799999, True),
        ]
    print("zero-site checks", tests, "surviving intervals", survivors, "head cases", count)
    expected = (
        [(2147480933, 2147480933, 2147480933), (2147477790, 2162201397, 2190261840)]
        if RATE == 2
        else [(2147483288, 2152041997, 2147483288), (2147453555, 2154229482, 2151166034)]
    )
    for (j, full, O, L, low, high, fine), checks in zip(bands, expected, strict=True):
        C = T - 1 - (0 if full else ERRORS // K)
        args = C, j, full, O, L, low, high, fine
        row = check_band(*args)
        plain = check_band(*args, pay=False)[0]
        weak = check_band(*args, trim=False)[0]
        print(
            "heads",
            j,
            "full",
            full,
            "minimum losses",
            row[-2],
            "with credit",
            row[0],
            "without",
            plain,
            "without zero-site refinement",
            weak,
            flush=True,
        )
        assert (row[0], plain, weak) == checks and row[0] <= LIMIT


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__, allow_abbrev=False)
    parser.add_argument("--local-only", action="store_true")
    parser.add_argument("--rate", type=int, choices=(2, 4), default=4, help="denominator of code rate")
    parser.add_argument("--workers", type=int, default=1)
    args = parser.parse_args()
    if not __debug__:
        parser.error("assertions must be enabled")
    if args.workers < 1:
        parser.error("a positive number of workers is required")
    small_peak = tiny_heads() if args.rate == 2 else 0
    initialize(args.rate)
    controls()
    if args.local_only:
        print("Controls only. No full threshold replay.")
    else:
        replay(args.workers, small_peak)
