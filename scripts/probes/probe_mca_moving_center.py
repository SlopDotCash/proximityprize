"""Integer certificate for the moving-center quarter-rate estimate."""

import argparse

if __name__ == "__main__":
    argparse.ArgumentParser(description=__doc__, allow_abbrev=False).parse_args()

from math import comb

from probe_mca_uncovered import (
    N,
    P,
    allocate,
    auxiliary,
    charges,
    conditioned,
    derivative,
    determinant,
    thresholds,
    union,
    up,
)


def center_cap(t, d, C, h, r, u, O, p, old):
    """Find a scalar cap, then verify positive surplus directly on the chosen board."""
    W = r * t - h * u * d
    v = (W - 1) // d
    T = comb(r + 1, 2)
    R = N * T - h * C * (T - comb(r - u + 1, 2)) + comb(h, 2) * d * u * u
    gap = (v + 1) * W - comb(v + 1, 2) * d - R
    bill = comb(v + 1, 2) * W - v * (v + 1) * (2 * v + 1) * d // 6
    best, choice = old, None
    assert 0 <= p <= d and v >= r >= h * u
    for k in range((r + 2) // 3, v + 1):
        step = gap - comb(k + 1, 2) * p
        if step <= 0:
            break
        price = (
            bill
            + comb(k + 1, 2) * W
            - comb(k + 1, 3) * d
            - k * comb(k + 1, 2) * p
            - k * (R - O * T)
            - O * comb(r + 1, 3)
        )
        s = max(v, price // step)
        if s < best:
            best, choice = s, k
    if choice is None:
        return old

    k = choice
    assert r <= 3 * k and v <= best
    columns = sum(
        (best + 1 - max(i, k)) * (W - i * d - max(k - i, 0) * p) for i in range(v + 1)
    )
    uncovered = sum((best + 1 - i) * (r - i) for i in range(r))
    assert uncovered >= (best + 1 - k) * T
    assert columns > (best + 1 - k) * (R - O * T) + O * uncovered
    return best


def intervals(j, C, d, O, full):
    """Disjoint ranges in decreasing order of the number of uncovered sites."""
    tiers = thresholds(4, j, O)
    if 3 <= j <= 42 and (full or j >= 10):

        def covered(i, degree):
            return up(2 * i * j * C - j * (j - 1) * (d - degree), i * (i + 1))

        i = max(range(1, j), key=lambda i: covered(i, 0))
        assert N - O == covered(i, 0)
        stops = (
            (30, 60, 90, 110, 130, 160, 220, 290, 390, 500, 590, 670, 730)
            if j == 3
            else (50, 80, 90, 100, 110, 120, 135, 150, 170)
        )
        for z in stops:
            degree = 10000 * z
            lower = N - covered(i, degree) + 1
            if lower <= (tiers[0][0] if tiers else 0):
                break
            assert lower <= O
            yield O, degree - 1, ((lower, *tiers[0][1:]) if tiers else None)
            O = lower - 1
    for tier in tiers:
        assert 0 < tier[0] <= O
        yield O, None, tier
        O = tier[0] - 1
    assert O >= 0
    yield O, None, None


def check(full):
    e, K, l, y = 535900000, 65000, 7, 195
    t, d = N - e, N // 4 - 1
    C = t - 1 - (0 if full else e // K)
    assert C > d and 3 * C > N + 2 * d and 6 * (t - d) >= N and C * C > N * d
    a, rows, gain = derivative(t, d, l, y)
    S0, B0 = conditioned(t, d, C, 0, 257, 2)
    assert S0 <= K
    total = tests = count = 0
    peak = ()
    for j in range(3 if full else 0, B0 + 1):
        U = union(j, C, d)
        if U > N:
            continue
        total += 1
        r, R = (151, 255) if j == 9 else (154, 257)
        h = min(j, 40)
        old_s, v = conditioned(t, d, C, h, r, 1)
        old_S, B = conditioned(t, d, C, h, R, 2)
        terms = charges(t, d, r, h, C, N - C if j >= 2 else N - d, l, a, y, v)
        for O, p, tier in intervals(j, C, d, N - U, full):
            count += 1
            s, S = old_s, old_S
            if p is not None:
                S = center_cap(t, d, C, h, R, 2, O, p, S)
                s = max(S, center_cap(t, d, C, h, r, 1, O, p, s))
            assert s >= S >= B >= v and P > max(2 * r * t * max(v, S), 2 * v * S, S * S)
            J = min(
                j * (e + 1), N + (j - 1) * O - (O // 2 if j >= 3 and not full else 0)
            )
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
                det(26, v, S)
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
                    if j == 3:
                        det(8, b2, min(S, s2))
                for b, H, E in terms:
                    polar = (4 if b <= a else 2) * b
                    if b <= b2 and j != 3:
                        add(b, min(d, g), polar * min(d, g) + H, E, b, min(S, s2))
                    den = min(d, g + D)
                    add(b, den, polar * den + H + D * b2, E + D * b * s2, b, S)
            room = 2 * N - J - (s - S) * (B - v)
            alpha, beta = allocate(
                lines, room, S, v, max(25, 4 * v + a, B + v), max(y, K, s - S)
            )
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
    print(
        "full",
        full,
        "unconditioned",
        S0,
        B0,
        "slope",
        a,
        rows,
        gain,
        "heads",
        total,
        "intervals",
        count,
        "endpoint checks",
        tests,
    )
    print("peak", peak, "slack", 2 * N - peak[0], "floor", e + 1)
    assert peak[0] <= 2 * N
    return peak[0]


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run with assertions enabled")
    assert P // 2**128 == 2 * N
    assert check(True) == 2147483396
    assert check(False) == 2147481925
