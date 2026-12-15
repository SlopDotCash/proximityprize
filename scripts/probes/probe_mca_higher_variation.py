"""Exact certificates for the three higher-variation MCA bounds.

See mca-higher-variation.md for the algebraic inputs. No floating point,
sampled triples, cached external counts, or compiled dependencies.
"""

import argparse

if __name__ == "__main__":
    argparse.ArgumentParser(description=__doc__, allow_abbrev=False).parse_args()

from fractions import Fraction as F
from math import ceil

if not __debug__:
    raise RuntimeError("the checks require assertions")

n = 2**30
P = 52435875175126190479447740508185965837690552500527637822603658699938581184513
B = P // (1 << 128)


def rank(m, W):
    """Local rank and jet-degree moment for V >= m+W-1."""
    # Five prefixes over 2j+3l=s, needed for both regions of gain >= g.
    q = [int(s % 2 == 0) for s in range(W + 1)]
    z = [s // 2 * q[s] for s in range(W + 1)]
    pref = [(0,) * 5]
    for s in range(W + 1):
        if s >= 3:
            q[s] += q[s - 3]
            z[s] += z[s - 3] + q[s - 3]
        a, b, c, d, e = pref[-1]
        u = q[s]
        v = z[s]
        pref.append((a + u, b + s * u, c + s * s * u, d + v, e + s * v))
    for g in range(min(W, 3 * m // 4) + 1):
        L = W - g
        T = g - (g + 2) // 3
        a, b, c, d, e = pref[L + 1]
        U = T + L
        count = (U + 1) * a - b
        twice = U * count - ((U + 1) * b - c) + 2 * ((U + 1) * d - e)
        if L and T >= 2:
            a, b, c, d, e = (x - y for x, y in zip(pref[L], pref[max(0, L - T // 2)]))
            U = T - 2 * L
            extra = (U + 1) * a + 2 * b
            count += extra
            twice += T * extra + 2 * ((U + 1) * d + 2 * e)
        assert twice % 2 == 0
        if g == 0:
            R = m * (m + 1) // 2 * count
            S = m * (m + 1) // 2 * (twice // 2) + m * (m - 1) * (m + 1) // 6 * count
        else:
            lo = (g + 2) // 3
            hi = m - g
            R -= (hi - lo + 1) * count
            S -= (hi - lo + 1) * (twice + (lo + hi) * count) // 2
    return R, S


def tables(W):
    """Layer populations and constant-time strip counts at index at most W."""
    # Gaussian numerator terms, shift a*t+b. c[-1] is encoded by c[0].
    terms = (
        (1, 1, -1),
        (1, 2, -1),
        (1, 3, -1),
        (2, 3, 1),
        (2, 4, 1),
        (2, 5, 1),
        (3, 6, -1),
    )
    c = [0] + [1] * (W + 1)
    ab = {}
    for a in (1, 2, 3):
        for j in range(a + 1, W + 2):
            c[j] += c[j - a]
    for a in (1, 2, 3):
        x, y = [0], [0]
        for j in range(1, W + 2):
            i = max(0, j - a)
            x.append(c[j] + x[i])
            y.append(y[i] + x[i])
        ab[a] = x, y

    def layer(t):
        return c[-1] + sum(sign * c[max(0, W + 1 - a * t - b)] for a, b, sign in terms)

    def pop(h, v, w):
        if min(h, v, w) < 0:
            return 0
        t = min(h, v)
        size = c[w + 1] * (t + 1) * (2 * h + 2 - t) // 2
        for a, b, sign in terms:
            j = max(0, w + 1 - b)
            end = max(0, j - (t + 1) * a)
            x, y = ab[a]
            size += sign * ((h + 1) * x[j] - y[j] - (h - t) * x[end] + y[end])
        return size

    return layer, pop


def volume(h, v, q):
    x = 360 * (2 * h * v - v * v) * q**3 - 330 * h * q**4 + 85 * q**5
    assert h >= v >= q >= 6 and q % 6 == 0 and x % 216 == 0
    return x // 216


def dual(H, V, T, h, d, w, x, y, z):
    """Mixed directional derivative of the scaled six-dimensional volume."""
    # Mixed derivative in directions (h,d,w) and (x,y,z).
    q = 864 * H * V - 432 * V * V - 360 * H * T + 83 * T * T

    def grad(i, j, l):
        return (864 * V - 360 * T) * i + 864 * (H - V) * j + (166 * T - 360 * H) * l

    q12 = 864 * (h * y + x * d - d * y) - 360 * (h * z + x * w) + 166 * w * z
    return (
        T
        * T
        * (
            T * T * q12
            + 4 * T * (w * grad(x, y, z) + z * grad(h, d, w))
            + 12 * w * z * q
        )
    )


def graph(k, A, h, d, w):
    """Upper bound on the degree of the embedded regular graph."""
    T = k * (w - 2) + 4
    R = k + 1
    V = max(k * (d - 1) + 1, T + 1)
    H = max(k * (h - 1) + 1, V + 1, 2**30 - A + 1)
    num = dual(H, V, T, h, d, w, h, d, w + 1)
    if T > 4 * R:
        num -= dual(H - R, V - R, T - 4 * R, h, d, w, h - 1, d - 1, w - 3)
    assert num > 0
    return (num + 20735) // 20736


def cost(k, A, h, d, w):
    if w <= 4:
        a = max(h - 1, 3, (2**30 - A + k) // k)
        b = max(d - 1, 2)
        t = w - 2
        return (
            (k + 4) ** 4
            * (24 * t * t * (2 * a * b - b * b) - 24 * a * t**3 + 7 * t**4)
            // 8
        )
    return graph(k, A, h, d, w)


def verify(rate, A, choices, middle, terminal, corners, verbose=True):
    k = n // rate
    D = k - 1
    gamma = A - D
    assert k < A < n and P > 2**200
    M = {}
    for role, (m, W, H) in choices.items():
        V = (m * A - 1) // D
        assert H >= V >= W + m - 1 and max(H, m * A) < P
        layer, pop = tables(W)
        c = j = 0
        for t in range(V + 1):
            l = (H + 1 - t) * layer(t)
            c += l
            j += t * l
        assert c == pop(H, V, W)
        R, S = rank(m, W)
        u = (H + 1) * R - S
        surplus = m * A * c - D * j - n * u
        assert surplus > 0, (A, role, surplus)
        M[role] = (m, W, V, H, surplus, pop)
        if verbose:
            print(role, (m, W, V, H), "moments", c, j, u, "surplus", surplus)
    m, W, v, h, _, _ = M["primary"]
    q = W + 2
    assert k > 7 * h and h * k >= n - A + 1
    base = h, v, q

    def bill(body, role):
        x, y, z = body
        assert k * x >= n - A + 1
        _, w, d, a, _, _ = M[role]
        r = max((a + x - 1) // x, (d + y - 1) // y, (w + z - 1) // z)
        return 4 * r * volume(x, y, z) * k**3

    # One budget for both P3 singular and P2. Boundary costs include both
    # the separant locus and the simultaneous multiplicity-jump locus.
    j = h * (2 * v - q) - v * v
    v3 = volume(*base)
    v2 = 3 * q * q * j + 7 * q**4 // 8
    v1 = 3 * q * j + q**3
    v0 = 2 * h * v - v * v
    assert 7 * q**4 % 8 == 0
    t = F(k * n, A)
    b1 = 2 * t + 1
    b2 = 3 * t * t + b1
    exc = ceil(5 * h + (v3 + v2) * (4 * k**3 + 2 * b2) + v1 * b2 + v0 * b1)
    early = bill(base, "early")
    mid = bill(middle, "mid")
    a, b, z = terminal
    last = max(bill(terminal, role) for role in ("short", "tall"))
    quarter = rate == 4
    if quarter:
        assert terminal == middle and (a, b, z) == (640, 34, 12)
        last = max(last, bill((a, 10, 6), "ten"))
    room = B - exc - early - mid
    if rate == 8:
        peel = bill(terminal, "peel")
        room -= peel
        if verbose:
            print("peel", peel)
    if rate == 16:
        room -= last
    assert room > last if rate != 16 else room > 0
    if verbose:
        print(
            "exception, early, mid, final, remaining for direct",
            exc,
            early,
            mid,
            last,
            room,
        )
    margins = []

    def test(role, x, y, w, lower=4, eta=gamma):
        m, W, V, H, surplus, pop = M[role]
        delta = max(y, lower) * D
        loss = 0
        for i in range(1, min(H // x, V // y, W // w) + 1):
            cap = min(V - i * y, (m * A - 1 - i * delta - (i - 1) * eta) // D)
            if cap < 0:
                break
            loss += eta * pop(H - i * x, cap, W - w * i)
        assert 0 < loss < surplus, (A, role, x, y, w, loss - surplus)
        margins.append((surplus - loss, role, x, y, w))

    def shrink(role, body):
        x, y, j = body
        test(role, x + 1, 1, 3)
        test(role, y + 1, y + 1, 3)
        test(role, (j + 1) // 3, (j + 1) // 3, j - 1)

    shrink("early", middle)
    if quarter:
        test("mid", 2, 2, 6)
        test("tall", 2, 2, 5, 5)
        test("tall", 2, 2, 5, 4, D // 3)
    else:
        shrink("mid", terminal)
    if rate == 8:
        test("peel", 3, 3, 7)
    for role, tests in corners.items():
        for x, y, w in tests:
            test(role, x, y, w)
            if role == "ten":
                assert quarter and y == 10 and w == 4
    # Every remaining degree triple either admits a proper cut or can be
    # counted directly. No monotonicity assumption on the graph degree.
    if verbose:
        for name in choices:
            if name != "primary":
                margin = min(m for m, role, *_ in margins if role == name)
                print(name, "maximum loss", M[name][4] - margin)
    worst = (0, 0, 0, 0)
    pair_max = 0
    direct = total = 0
    for w in range(3, {4: 6, 8: 7, 16: z - 1}[rate]):
        for d in range((w + 2) // 3, b + 1):
            total += a - d + 1
            if quarter and w == 5:
                continue
            stop = min(
                [a + 1]
                + [
                    x
                    for role, tests in corners.items()
                    for x, y, l in tests
                    if y <= d and l <= w and (role != "ten" or d == 10)
                ]
            )
            for x in range(d, stop):
                value = cost(k, A, x, d, w)
                if rate == 8 and w == 3:
                    # A second remaining factor is possible only for two index-three factors.
                    pair_max = max(pair_max, value)
                    assert value * 2 <= room
                direct += 1
                worst = max(worst, (value, x, d, w))
    if pair_max:
        print("one of two", pair_max)
    assert worst[0] <= room, (A, worst, room)
    print(
        "PASS",
        rate,
        A,
        "floor",
        n - A + 1,
        "tests",
        len(margins),
        "minimum margin",
        min(margins),
        "direct",
        direct,
        "of",
        total,
        "worst",
        worst,
        "spare",
        room - worst[0],
    )


def main():
    verify(
        4,
        486600000,
        {
            "primary": (60, 46, 1730),
            "early": (119, 92, 3460),
            "mid": (1800, 1404, 120000),
            "short": (12000, 9720, 192000),
            "tall": (6000, 4710, 5400000),
            "ten": (30000, 23550, 300000000),
        },
        (640, 34, 12),
        (640, 34, 12),
        {
            "short": [(230, 9, 3), (155, 23, 3), (228, 4, 4), (191, 8, 4), (165, 9, 4)],
            "tall": [(11, 11, 4)],
            "ten": [(146, 10, 4)],
        },
    )
    verify(
        8,
        323370000,
        {
            "primary": (56, 52, 3202),
            "early": (111, 108, 6300),
            "mid": (1200, 1180, 45000),
            "peel": (2000, 1910, 200000),
            "short": (30000, 29850, 630000),
            "tall": (36000, 34632, 72000000),
        },
        (1150, 41, 18),
        (500, 28, 12),
        {
            "short": [
                (275, 16, 4),
                (244, 6, 5),
                (218, 11, 5),
                (305, 2, 6),
                (215, 6, 6),
            ],
            "tall": [(12, 12, 5), (7, 7, 6)],
        },
    )
    verify(
        16,
        214950000,
        {
            "primary": (66, 76, 5156),
            "early": (131, 150, 9700),
            "mid": (1000, 1160, 80000),
            "short": (12000, 14280, 384000),
            "tall": (12000, 13800, 3120000),
        },
        (2200, 85, 24),
        (1300, 48, 12),
        {
            "short": [
                (687, 26, 5),
                (469, 12, 6),
                (346, 29, 6),
                (279, 39, 6),
                (460, 5, 7),
                (425, 16, 7),
                (396, 17, 7),
                (456, 3, 8),
            ],
            "tall": [
                (312, 18, 7),
                (145, 22, 7),
                (243, 11, 8),
                (91, 17, 8),
                (66, 3, 9),
                (52, 4, 10),
            ],
        },
    )


if __name__ == "__main__":
    main()
