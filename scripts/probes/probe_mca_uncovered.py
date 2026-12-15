"""Exact finite comparisons for mca-uncovered.md. Run directly with Python 3."""

import argparse

if __name__ == "__main__":
    argparse.ArgumentParser(description=__doc__, allow_abbrev=False).parse_args()

from functools import lru_cache
from math import comb

from probe_mca_tangent_rank import N, P, board, derivative, union, up


def cost(s, r):
    return (s + 1) * comb(r + 1, 2) - comb(r + 1, 3)


def shape(W, d, min_plane, row_cost):
    v = (W - 1) // d

    def gap(s):
        return sum((s + 1 - i) * (W - d * i) for i in range(v + 1)) - row_cost(s)

    step = gap(1) - gap(0)
    assert step > 0
    s = max(min_plane, v, 1 + (-gap(0)) // step)
    assert s == max(min_plane, v) or gap(s - 1) <= 0
    assert gap(s) > 0
    return s, v


@lru_cache(None)
def conditioned(t, d, C, h, r, u):
    def rows(s):
        return (
            N * cost(s, r)
            - h * C * (cost(s, r) - cost(s, r - u))
            + comb(h, 2) * d * u * u * (s + 1)
        )

    s, v = shape(r * t - h * u * d, d, r, rows)
    assert board(t, d, C, h, u, r, s)[0] == v
    return s, v


def auxiliary(t, d, L, D, r, u):
    assert L > D > 0 and u > 0

    def rows(s):
        return (N - L) * cost(s, r) + L * cost(s, r + u)

    s, v = shape(r * t + u * (L - D), d, r + u, rows)
    assert sum((s + 1 - i) * (r * t + u * (L - D) - d * i) for i in range(v + 1)) > (
        (N - L) * sum((s + 1 - i) * (r - i) for i in range(r))
        + L * sum((s + 1 - i) * (r + u - i) for i in range(r + u))
    )
    return s, v


def thresholds(rate, j, O):
    if rate == 2:
        return {
            4: [(57000000, 11000000, 132, 20), (41000000, 7000000, 125, 23)],
            5: [(52000000, 9000000, 123, 22)],
            8: [(40000000, 6000000, 109, 23)],
        }.get(j, [])
    if j == 3:
        return [
            (243000000, 98000000, 48, 12),
            (195000000, 71000000, 39, 14),
            (150000000, 50000000, 39, 16),
        ]
    if j in (4, 5):
        return [(150000000, 50000000, 45, 17)]
    if j >= 6 and O >= 42000000:
        L = 9 * O // 10
        return [(L, 28 * L // 100, 56, 26)]
    return []


@lru_cache(None)
def charges(t, d, r, h, C, x, l, a, y, v):
    """Return (b,H,E) with sum(c_i + lost_i) <= m*H + E."""
    W = r * t - h * d - 1
    A = r * N - h * C - W
    assert A > 0 and x > 0
    terms = []
    for b in range(2, v + 1):
        w = min(W, b * t - 1)
        assert w >= d * b
        if b <= a:
            terms.append((b, 6 * b * w + (2 * b + 1) * N, 0))
            continue
        for k in (1, 2):
            c, Y, T, q = a + 1 - k, y + 1 - k, l * t + k - 1 - (k - 1) * d, l - k
            assert Y > c > q and T >= c * d and Y * d >= q * N and b * d > t

            # Numerator/denominator form of the maximum at the two ends or the corner.
            def linear(u, z, b=b, c=c, T=T, q=q):
                loss = max(0, A * d * z - x * (W * z - u))
                H = 2 * (c - q) * u + (2 * b * (T - c * d) + q * t + N - T) * z
                return up(d * H - q * loss, d * z)

            H = max(linear(b * d, 1), linear(w, 1))
            kink = x * W - A * d
            if b * d * x <= kink <= w * x:
                H = max(H, linear(kink, x))
            # Concave quadratic at the stationary point clipped to [bd,w].
            z = Y - q
            u = min(z * w, max(z * b * d, t * (z + (Y - c) * b)))
            E = up(
                t * (2 * b * (Y - c) * u + b * b * ((2 * c - Y) * d - T) * z) - (u - t * z) ** 2,
                t * z,
            )
            assert H >= 0 and E >= 0
            terms.append((b, H, E))
    return terms


def determinant(t, d, C, j, S, z):
    def tri(i):
        return comb(i + 2, 2)

    if z == 1:
        levels = [(S, 1, 1)]
    else:
        o = max(range(1, z + 1), key=lambda k: k * tri(z) * t - N * comb(k + 2, 3))
        levels = [(6, 1, 1), (12, 3, 2), (z * (z - 1), 4, 3), (S, z, o)]
    low = 2
    for high, k, o in levels:
        if low > S:
            break
        assert k * (k - 1) < low <= high and 0 < o <= k
        f = min(k + 1, j, 3)
        F = tri(k) - f
        g = o * (tri(k) * t - f * (t - C)) - N * comb(o + 2, 3) - d * k * (k + 1) * (k + 2) // 3
        assert g > 0 and F > 0
        # Check all possible residual degrees of the flat equations.
        for x in range(k + 1):
            yield low, min(high, S), 2 * g, 4 * g * (1 + k - x), g * x * x, 2 * k * min(F, tri(x))
        low = high + 1
    assert low > S


def allocate(lines, room, S, v, lower, base):
    """Eliminate the value price, then check integer candidates directly."""
    assert S > 0 and v > 0
    upper = (room - base * v) // S
    for b, g, slope, offset, lo, hi in lines:
        for m in (lo, hi):
            # beta <= (room-alpha*S)/v implies den*alpha >= val.
            den = g * (m * v - b * S)
            val = (slope * m + offset) * v - b * g * room
            if den > 0:
                lower = max(lower, up(val, den))
            elif den < 0:
                upper = min(upper, val // den)
            else:
                assert val <= 0
    for alpha in range(lower, min(lower + v, upper + 1)):
        beta = base
        for b, g, slope, offset, lo, hi in lines:
            m = hi if slope > g * alpha else lo
            beta = max(beta, up((slope - g * alpha) * m + offset, g * b))
        if alpha * S + beta * v <= room:
            return alpha, beta
    raise AssertionError("no verified prices in candidate range")


def check(rate, e, K, r, R, l, y):
    t, d = N - e, N // rate - 1
    C = t - 1 - e // K
    assert C > d and 3 * C > N + 2 * d and 6 * (t - d) >= N and C * C > N * d
    a, rows, gain = derivative(t, d, l, y)
    S0, B0 = conditioned(t, d, C, 0, R, 2)
    assert S0 <= K
    total = tests = intervals = 0
    peak = ()
    for j in range(B0 + 1):
        U = union(j, C, d)
        if U > N:
            continue
        total += 1
        h = min(j, 40)
        s, v = conditioned(t, d, C, h, r, 1)
        S, B = conditioned(t, d, C, h, R, 2)
        assert s >= S >= B >= v and P > max(2 * r * t * max(v, S), 2 * v * S, S * S)
        terms = charges(t, d, r, h, C, N - C if j >= 2 else N - d, l, a, y, v)
        O = N - U
        for tier in thresholds(rate, j, O) + [None]:
            intervals += 1
            J = min(j * (e + 1), N + (j - 1) * O)
            lines = []

            def add(b, g, coef, offset, lo, hi, lines=lines):
                if lo <= hi:
                    lines.append((b, g, coef, offset, lo, hi))

            def det(z, max_b, max_m, j=j, terms=terms):
                for lo, hi, g, Bc, Cc, weight in determinant(t, d, C, j, max_m, z):
                    for b, H, E in terms:
                        if b <= min(max_b, hi):
                            # A discarded label uses d units of the same slope charge.
                            rebate = 2 * g if b > a and weight * d >= g else 0
                            add(
                                b,
                                g,
                                (Bc - rebate) * b + Cc + weight * H,
                                weight * E,
                                max(lo, b),
                                hi,
                            )

            if j < 3:
                det((1 if j else 24) if rate == 2 else 26, v, S)
            else:
                Y0 = N - O
                j2 = j * (j - 1)
                g = max(
                    Y0 - e - d - (Y0 * i * (i + 1) - 2 * i * j * C + j2 * d) // j2
                    for i in range(1, j)
                )
                assert g > 0
                D = s2 = b2 = 0
                if tier:
                    L, D, r2, u = tier
                    assert L <= O
                    s2, b2 = auxiliary(t, d, L, D, r2, u)
                    if rate == 4 and j == 3:
                        det(8, b2, min(S, s2))
                for b, H, E in terms:
                    polar = (4 if b <= a else 2) * b
                    if b <= b2 and not (rate == 4 and j == 3):
                        add(b, min(d, g), polar * min(d, g) + H, E, b, min(S, s2))
                    den = min(d, g + D)
                    add(b, den, polar * den + H + D * b2, E + D * b * s2, b, S)
            room = 2 * N - J - (s - S) * (B - v)
            alpha, beta = allocate(lines, room, S, v, max(25, 4 * v + a, B + v), max(y, K, s - S))
            for b, g, slope, offset, lo, hi in lines:
                for m in (lo, hi):
                    assert slope * m + offset <= g * (alpha * m + beta * b)
                    assert b * (y + 2 * m) + m * (a + 2 * b) <= alpha * m + beta * b
                    tests += 1
            bill = J + (s - S) * (B - v) + alpha * S + beta * v
            assert bill == max(
                J + (s - m) * (B - b) + (v - b) * (S - m) + alpha * m + beta * b
                for m in (0, S)
                for b in (0, v)
            )
            peak = max(peak, (bill, j, O, alpha, beta, s, v, S, B))
            if tier:
                O = tier[0] - 1
    print(
        "rate",
        rate,
        "slope",
        a,
        rows,
        gain,
        "heads",
        total,
        "intervals",
        intervals,
        "endpoints",
        tests,
    )
    print("peak", peak, "slack", 2 * N - peak[0], "floor", e + 1)
    assert peak[0] <= 2 * N
    return peak[0]


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run with assertions enabled")
    assert P // 2**128 == 2 * N
    assert check(2, 313969029, 146000, 233, 401, 11, 317) == 2147483022
    assert check(4, 535829460, 50000, 142, 240, 7, 191) == 2147483512
