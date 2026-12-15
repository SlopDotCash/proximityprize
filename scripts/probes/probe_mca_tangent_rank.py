"""Check the integer inequalities in mca-tangent-rank.md, with no floating point.

The rank, geometry and tangent argument are in the note. This script checks
the hypotheses and the final allocation, including every integer flat rank.
"""

import argparse

if __name__ == "__main__":
    argparse.ArgumentParser(description=__doc__, allow_abbrev=False).parse_args()

from math import comb

N = 1 << 30
P = N * ((1 << 129) + 13) + 1
# At h = min(j,5) use (r,s,R,S). The drops for h>0 are 1 and 2.
PROFILES = {
    2: (
        313906003,
        120000,
        11,
        306,
        (
            (199, 358604, 377, 68240),
            (202, 285840, 377, 67735),
            (209, 194672, 377, 67246),
            (209, 192788, 377, 66773),
            (209, 190948, 377, 66315),
            (209, 189154, 379, 65873),
        ),
    ),
    4: (
        535637031,
        60000,
        7,
        180,
        (
            (114, 166957, 216, 31842),
            (115, 142831, 216, 31553),
            (115, 141065, 217, 31269),
            (115, 139329, 216, 30991),
            (118, 100255, 217, 30718),
            (118, 99050, 216, 30451),
        ),
    ),
}


def up(x, y):
    assert y > 0
    return -(-x // y)


def board(t, d, C, h, u, r, s):
    W = r * t - h * u * d
    v = (W - 1) // d
    assert s >= v >= r >= u * h

    def rows(k):
        return sum((s + 1 - a) * (k - a) for a in range(k))

    base = rows(r)
    diff = base - rows(r - u)
    correction = u * u * (s + 1)
    for i in range(h + 1):
        assert rows(r - i * u) + i * diff <= base + comb(i, 2) * correction
    cost = N * base - h * C * diff + comb(h, 2) * d * correction
    cols = sum((s + 1 - a) * (W - a * d) for a in range(v + 1))
    assert cols > cost
    return v, W, cols - cost


def derivative(t, d, l, y):
    a = (l * t - 1) // d
    assert a == (l * t + 1) // d and y >= max(a, l + 2) and a > l > 2
    columns = sum(
        (y + 1 - w) * (l * t - d * w + h) for w in range(a + 1) for h in range(min(w, 2) + 1)
    )
    rows = sum(
        (y + 1 - w) * min(l - k, min(w, 2) + 1 - max(0, w - k))
        for k in range(l)
        for w in range(k + 3)
    )
    assert columns > N * rows
    return a, rows, columns - N * rows


def union(j, C, d):
    U = max([0] + [up(2 * i * j * C - j * (j - 1) * d, i * (i + 1)) for i in range(1, j)])

    # Independent check by distributing j*C marks as evenly as possible.
    def pairs(k):
        q, r = divmod(j * C, k)
        return k * comb(q, 2) + r * q

    if j >= 2:
        assert pairs(U) <= comb(j, 2) * d < pairs(U - 1)
    return U


def bands(rate, j, S):
    if j >= (3 if rate == 2 else 4):
        return [(S, 0, 0)]
    if rate == 2 and j:
        return [(S, 1, 1)]
    return [(6, 1, 1), (12, 3, 2), (182, 4, 3), (S, 14, 12 if rate == 2 else 10)]


def prices(rate, j, S, t, C, d, U):
    low = 2
    for high, z, o in bands(rate, j, S):
        assert low <= high
        if z == 0:
            g = t + U - N - d
            assert g > 0 and j >= 3
            yield low, high, g, [(1, 1, 0, 2)]
        else:
            assert low > z * (z - 1) and 0 < o <= z
            f = min(j, 3, z + 1)
            F = comb(z + 2, 2) - f
            g = o * (F * t + f * C) - sum(
                (i + 1) * (d * i + N * max(0, o - i)) for i in range(z + 1)
            )
            assert g > 0 and F > 0
            flats = []
            for r in range(F):
                k = r + f
                if k <= z:
                    c, beta = k, 0
                else:
                    u = next(i for i in range(z + 1) if comb(i + 2, 2) > k)
                    c, beta = 0, 2 * u
                flats.append(((F - r) * z, (F - r) * o, c, beta))
            yield low, high, g, flats
        low = high + 1
    assert low == S + 1


def heights(t, d, l, y, a, b, w, delta):
    if b <= a:
        return 6 * b * w, 0, (2 * b + 1) * N, 0
    assert t < b * d <= w < b * t
    q = l - 2
    H = 2 * (a - q - 1) * w + 2 * b * (l * t + 1 - a * d) - q * delta + (q + 1) * t * (delta < N)
    E = (
        y * b * (2 * w - b * d)
        - 2 * b * a * (w - b * d)
        - b * b * (l * t - 1)
        - (y - q - 1) * ((w - t) ** 2 // t)
    )
    F, I = (a + 1) * N, b * (y - a) * N
    assert H > 0 and E >= 0
    # Check domination separately for each possible actual derivative degree.
    for h in (1, 2):
        A, Y, T, Q = a + 1 - h, y + 1 - h, l * t - 1 + h - (h - 1) * d, l - h
        assert Y > A > Q and T >= A * d
        assert F >= (A + 1) * N and I >= b * (Y - A) * N
        lam = w if delta >= N else w - t
        assert H >= 2 * A * w + 2 * b * (T - A * d) - Q * (w + delta + lam)
        assert E >= Y * b * (2 * w - b * d) - 2 * b * A * (w - b * d) - b * b * T - (Y - Q) * (
            (w - t) ** 2 // t
        )
        assert t * ((A - Q) * b + (Y - A) * b) > (Y - Q) * (w - t)
    return H, E, F, I


def check(rate):
    e, K, l, y, boards = PROFILES[rate]
    t, d = N - e, N // rate - 1
    C = t - 1 - e // K
    assert C > d and 3 * C > N + 2 * d and 6 * (t - d) >= N and C * C > N * d
    a, rows, margin = derivative(t, d, l, y)
    print("rate", rate, "slope", l, a, y, "rows", rows, "surplus", margin)
    caps = []
    for h, (r, s, R, S) in enumerate(boards):
        v, W, c1 = board(t, d, C, h, int(h > 0), r, s)
        B, _, c2 = board(t, d, C, h, 2 * int(h > 0), R, S)
        assert v <= B <= S <= s and P > max(2 * r * t * max(v, S), 2 * v * S, S * S)
        caps.append((v, W, B))
        print("  heads", h, "caps", v, B, "surpluses", c1, c2)
    assert boards[0][3] <= K
    cases = tests = 0
    peak = ()
    for j in range(caps[0][2] + 1):
        U = union(j, C, d)
        if U > N:
            continue
        cases += 1
        J = min(j * (e + 1), U + j * (N - U))
        h = min(j, 5)
        r, s, R, S = boards[h]
        v, W, B = caps[h]
        alpha = max(25, a + 4 * v, B + v)
        beta = max(y, K, s - S)
        lines = []
        for lo, hi, g, flats in prices(rate, j, S, t, C, d, U):
            for b in range(2, min(v, hi) + 1):
                w = min(b * t, W) - 1
                assert w >= b * d
                delta = max(0, r * e - h * (C - d) - (v - b) * (N - d))
                H, E, F, I = heights(t, d, l, y, a, b, w, delta)
                for x, z, c, beta0 in flats:
                    slope = g * ((2 + beta0) * b + c) + x * H + z * F
                    offset = x * E + z * I
                    if hi == S:
                        alpha = max(alpha, up(slope, g))
                    lines.append((slope, offset, g, b, max(lo, b), hi))
        for slope, offset, g, b, lo, hi in lines:
            beta = max(
                beta, up((slope - g * alpha) * (hi if slope >= g * alpha else lo) + offset, g * b)
            )
        for slope, offset, g, b, lo, hi in lines:
            for m in (lo, hi):
                assert g * (alpha * m + beta * b) >= slope * m + offset
                assert alpha * m + beta * b >= b * (y + 2 * m) + m * (a + 2 * b)
                tests += 1
        cap = J + (s - S) * (B - v) + alpha * S + beta * v
        assert cap == max(
            J + (s - M) * (B - L) + (v - L) * (S - M) + alpha * M + beta * L
            for M in (0, S)
            for L in (0, v)
        )
        assert cap <= 2 * N
        peak = max(peak, (cap, j, U, J, alpha, beta))
    print(
        "  cases", cases, "endpoints", tests, "peak", peak, "slack", 2 * N - peak[0], "floor", e + 1
    )
    return peak[0]


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run with assertions enabled")
    assert P // 2**128 == 2 * N
    assert check(2) == 2147473871
    assert check(4) == 2147469651
