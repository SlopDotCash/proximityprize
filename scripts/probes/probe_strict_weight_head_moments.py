#!/usr/bin/env python3
"""Exact height-sensitive occupancy and strict-weight replay at P2 quarter.

The surface argument is written mathematics. This is its finite arithmetic
certificate; the separate Lean module proves universal local ingredients.
"""

# SPDX-License-Identifier: MIT OR Apache-2.0
import argparse
from fractions import Fraction
from random import Random
import probe_integer_head_occupancy as previous
from collections import Counter
from math import comb
from probe_mca_uncovered import shape, cost
from functools import lru_cache

engine = previous.engine
N, P, D = engine.N, engine.P, engine.D
R, COMPANION, A, Q, B1, ALPHA = (
    engine.R,
    engine.COMPANION,
    engine.A,
    engine.Q,
    engine.B1,
    engine.ALPHA,
)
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
    print("parameters", ERRORS, K, Y, Y1, flush=True)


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


def split_plane(b, m, L, hmin, top, wmin):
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


def adjusted(b, w, q, c, y, t0, f, wmin):
    ell = f * (b - 1)
    den = 4 * (500 * b - ell - 1000)
    hs = []
    fs = []
    for W in (wmin, w):
        numer = 1000 * (2 * W - b * D) * (b - 1) + 250 * N * b * b - (b - 1) * engine.RATIO * W
        assert numer >= 0 and den > 0
        delta = up(SCALE * numer, den)
        sum1 = (1000 * N * ell - SCALE * delta) // (1000 * SCALE)
        sum2 = (ell * engine.RATIO * W - (ell + SCALE) * delta) // (1000 * SCALE)
        hs.append(2 * c * W + 2 * b * (t0 - c * D) + N - t0 - q * (engine.RATIO * W // 1000 + sum1))
        fs.append(2 * b * (y - c) * W + b * b * ((2 * c - y) * D - t0) - (y - q) * sum2)
    return max(hs), max(fs)


@lru_cache(None)
def graph(b, w, clipped=False, wmin=None):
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
            2 * c * W
            + 2 * b * (t0 - c * D)
            + q * T
            + N
            - t0
            - q * ((1000 + engine.RATIO) * W) // 1000
            for W in (wmin, w)
        )
        z = y - q
        u = min(z * w, max(z * wmin, T * (z + (y - c) * b)))
        F = up(
            T * (2 * b * (y - c) * u + b * b * ((2 * c - y) * D - t0) * z) - (u - T * z) ** 2, T * z
        )
        if clipped:
            H, F = adjusted(b, w, q, c, y, t0, clipped, wmin)
        if b > engine.MIX:
            H += engine.ORDER * T + 1
            F += b * b * (engine.ORDER * T + 1) + 2 * A * b * (w - b * D)
        out.append((H, F))
    return out


def weight_bands(b, w, h, C):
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
    """Propose a board; accept only after a pointwise and strict surplus check."""
    baseline = engine.centered(C, h, r, u, O, L, H, old)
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
    columns = sum((best + 1 - max(i, k)) * (W - i * D - max(k - i, 0) * H) for i in range(v + 1))
    uncovered = sum((best + 1 - i) * (r - i) for i in range(r))

    def layers(q):
        return sum((best + 1 - max(i, k)) * (q - i) for i in range(q))

    # The affine surplus above merely proposes a board. For proof, interpolate
    # a quadratic majorant in the number w of core marks and check both ends.
    F = [layers(r - u * w) for w in range(h + 1)]
    assert all(
        f == (best + 1 - k) * comb(r - u * w + 1, 2) - cubic(r - u * w - k) for w, f in enumerate(F)
    )
    i = min(h - 2, m)
    diff = F[i + 1] - F[i]
    den = comb(h - i, 2)
    c = F[h] - F[i] - (h - i) * diff
    a = (F[i] - i * diff) * den + c * comb(i + 1, 2)
    b = diff * den - c * i
    assert den > 0 and c >= 0
    assert all(a + b * w + c * comb(w, 2) >= f * den for w, f in enumerate(F))
    for o in (L, O):
        if (columns - o * uncovered) * den <= (N - o) * a + h * C * b + comb(h, 2) * (D - hmin) * c:
            return baseline
    return min(best, baseline)


heights = previous.heights


def check_band(C, j, full, O, L, H, caps, stats, al=ALPHA, minimum_height=0):
    # Adapted from the frozen integer-head verifier. Every price is an
    # upper bound; alternative valid interpolation boards may be minimized.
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
                for wmin, w1, s1, v1 in weight_bands(b, w, h, C):
                    u, vv = (None, None) if s1 is None else (s1 * b, v1 - al)
                    for l0, h0, clip in split_plane(b, m, L, minimum_height, top, wmin):
                        for slope_index, (H1, E1) in enumerate(graph(b, w1, clip, wmin)):
                            for low, hi, plane, val, price in lines:
                                if low > h0 or hi < l0:
                                    continue
                                slope = H1 + plane + ((4 if b <= A else 2) * b - al) * price
                                H2, E2 = graph(b, w1, False, wmin)[slope_index]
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
    rng = Random(2111)
    assert (N, D, P // 2**128) == (1073741824, 268435455, 2147483648)
    for _ in range(1000):
        b = rng.randrange(97, 409)
        m = rng.randrange(b, 100001)
        low = rng.randrange(b * D, b * T)
        high = rng.randrange(low, b * T)
        L = rng.randrange(0, 150000001)
        hmin = rng.choice((0, 100000, 400000, 650000, 1000000))
        top = rng.randrange(330, 451)
        intervals = list(split_plane(b, m, L, hmin, top, low))
        assert intervals[0][0] == b and intervals[-1][1] == m
        for i, (lo, hi, f) in enumerate(intervals):
            assert lo <= hi and (i == 0 or intervals[i - 1][1] + 1 == lo)
            if f:
                assert f <= top and (lo - 1) * SCALE * hmin + SCALE * (low - D) >= f * (b - 1) * (
                    N - L
                )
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
        for W in (low, high):
            raw = Fraction(
                (2 * W - b * D) * (b - 1) + Fraction(N * b * b, 4) - (b - 1) * kappa * W,
                4 * (Fraction(b, 2) - ell - 1),
            )
            rounded = Fraction(-((-raw * 1000).__floor__()), 1000)
            a = (N * ell - rounded).__floor__()
            c2 = (ell * kappa * W - (ell + 1) * rounded).__floor__()
            hs.append(2 * c * W + 2 * b * (t0 - c * D) + N - t0 - q * ((kappa * W).__floor__() + a))
            fs.append(2 * b * (y - c) * W + b * b * ((2 * c - y) * D - t0) - (y - q) * c2)
        assert adjusted(b, high, q, c, y, t0, f, low) == (max(hs), max(fs))
        # Independently evaluate exact unrounded affine expressions inside the interval.
        W = rng.randrange(low, high + 1)
        raw = Fraction(
            (2 * W - b * D) * (b - 1) + Fraction(N * b * b, 4) - (b - 1) * kappa * W,
            4 * (Fraction(b, 2) - ell - 1),
        )
        H = 2 * c * W + 2 * b * (t0 - c * D) + N - t0 - q * (kappa * W + N * ell - raw)
        F = (
            2 * b * (y - c) * W
            + b * b * ((2 * c - y) * D - t0)
            - (y - q) * (ell * kappa * W - (ell + 1) * raw)
        )
        assert H <= max(hs) and F <= max(fs)
    count = 0
    for C in (T - 1, T - 1 - ERRORS // K):
        for j in range(3, COMPANION + 1):
            for hmin in (0, 100000, 650000, 1000000):
                r = j - 1
                f = level(j, C, hmin)
                if f <= 330:
                    continue
                u = min(r, max(0, r * f // SCALE))
                v = min(r, max(0, f * r * (C - D) // (f * N - SCALE * D)))
                delta = SCALE * (u + v + 1) - 2 * r * f
                assert 0 <= u < v <= r and delta > 0
                assert (v - u) * delta * D >= f * (
                    r * (r - 1) * (D - hmin) - 2 * v * r * C + v * (v + 1) * N
                )
                count += 1
    # Intervals are disjoint, exhaustive, and carry exactly the proper-resultant
    # witness of the earlier interface. No positive lower bound is invented.
    for _ in range(1000):
        b = rng.randrange(2, 409)
        w = rng.randrange(b * D, b * T)
        h = rng.randrange(0, 41)
        C = T - 1
        new = list(weight_bands(b, w, h, C))
        old = list(engine.weight_bands(b, w, h, C))
        assert new[0][1] == w and new[-1][0] == b * D
        assert len(new) == len(old)
        for i, ((lo, hi, s, v), (oldhi, olds, oldv)) in enumerate(zip(new, old)):
            assert (hi, s, v) == (oldhi, olds, oldv) and lo <= hi
            if i:
                assert new[i - 1][0] == hi + 1
            if s is not None:
                assert any(
                    s == ss and v == vv and lo >= cut + 1
                    for cut, ss, vv in engine.extra_boards(h, C)
                )
    # This complete row demonstrates a gain over the integer occupancy price.
    caps = {b: engine.quotient(b, Counter()) for b in range(2, engine.V_MAX + 1)}
    args = (T - 1, 11, True, 82746808, 82380142, 1099999, caps, Counter())
    for name in ("ERRORS", "T", "K", "Y", "Y1"):
        setattr(previous, name, globals()[name])
    previous.graph.cache_clear()
    previous.level.cache_clear()
    old = previous.check_band(*args, minimum_height=1000000)[0]
    new = check_band(*args, minimum_height=1000000)[0]
    assert new == 2145526708 and new < old
    print("complete-row old/new", old, new, flush=True)
    print(
        "local checks: 1000 plane partitions, 1000 Fraction endpoint/interior charges,",
        count,
        "height occupancy certificates, 1000 strict weight partitions",
        flush=True,
    )


def main():
    parser = argparse.ArgumentParser(description=__doc__, allow_abbrev=False)
    parser.add_argument("--local-only", action="store_true")
    args = parser.parse_args()
    if not __debug__:
        raise SystemExit("Run without -O: exact checks use assertions.")
    import resource, time

    resource.setrlimit(resource.RLIMIT_AS, (4 * 1024**3, 4 * 1024**3))
    started = time.monotonic()
    configure(536035000)
    local_checks()
    if args.local_only:
        print("LOCAL CHECKS ONLY; no full allocation run", flush=True)
        return
    engine.derivative(engine.ORDER, 2, A, Y)
    engine.derivative(engine.OTHER, Q, B1, Y1)
    cap = max(replay(True), replay(False))
    assert cap == 2145526708 < 2 * N
    print(
        "unrestricted WRITTEN first-failure floor",
        ERRORS + 1,
        "cap",
        cap,
        "margin",
        2 * N - cap,
        "seconds",
        time.monotonic() - started,
        "peak_KiB",
        resource.getrusage(resource.RUSAGE_SELF).ru_maxrss,
        flush=True,
    )


if __name__ == "__main__":
    main()
