"""Exact contact and label counts for mca-adaptive-contact.md.

Uniform profiles use the earlier verifier. The local differences on the
largest auxiliary would be expensive to tabulate in full. Here all progressions
are summed by integral finite differences on known polynomial pieces.
"""

import argparse

if __name__ == "__main__":
    argparse.ArgumentParser(description=__doc__, allow_abbrev=False).parse_args()

from fractions import Fraction
from functools import lru_cache
from itertools import pairwise
from math import ceil, comb

from probe_mca_higher_variation import B, P, cost, n, rank, tables, volume

if not __debug__:
    raise RuntimeError("enable assertions")


def differences(row):
    while row:
        yield row[0]
        row = [y - x for x, y in pairwise(row)]


def progression(start, stop, step, degree, f):
    """Sum polynomial values at start+j*step, up to but excluding stop."""
    length = len(range(start, stop, step))
    row = [f(start + j * step) for j in range(min(degree + 1, length))]
    return sum(a * comb(length, j + 1) for j, a in enumerate(differences(row)))


def period_six(values, degree):
    coeff = [list(differences(values[a::6])) for a in range(6)]
    assert all(len(c) > degree + 1 and not any(c[degree + 1 :]) for c in coeff)

    def evaluate(i):
        if i < 0:
            return 0
        return sum(x * comb(i // 6, j) for j, x in enumerate(coeff[i % 6][: degree + 1]))

    return evaluate


def prepare():
    # Number and degree moment on the slice 2j + 3l = i.
    counts, moments = [], []
    for i in range(60):
        vals = [j + l for l in range(i // 3 + 1) for j in range(i // 2 + 1) if 2 * j + 3 * l == i]
        counts.append(len(vals))
        moments.append(sum(vals))
    # C(i) counts triples u+2j+3l <= i.
    C = [sum((i + 1 - a) * v for a, v in enumerate(counts[: i + 1])) for i in range(60)]
    sums = []
    for vals, deg in [(counts, 1), (moments, 2)]:
        for r in range(4 - deg):
            prefix, total = [], 0
            for i, val in enumerate(vals):
                total += val * i**r
                prefix.append(total)
            sums.append(period_six(prefix, deg + r + 1))
    return period_six(C, 3), sums


triple_count, prefixes = prepare()


@lru_cache(maxsize=32768)
def layer_gain(W, g):
    """Count and first moment of eligible positive-index triples at gain g."""
    L, T = W - g, 2 * g // 3
    a, b, c, d, e = (f(L) for f in prefixes)
    U = L + T
    count = (U + 1) * a - b
    twice = U * count - (U + 1) * b + c + 2 * ((U + 1) * d - e)
    lo = L - g // 3 - 1
    a, b, _, d, e = (f(L - 1) - f(lo) for f in prefixes)
    extra = (T - 2 * L + 1) * a + 2 * b
    count += extra
    twice += T * extra + 2 * ((T - 2 * L + 1) * d + 2 * e)
    assert twice % 2 == 0
    return count, twice // 2


@lru_cache(maxsize=16384)
def summed_rank(m, W):
    if m <= 0:
        return 0, 0
    size, moment = layer_gain(W, 0)
    count = comb(m + 1, 2) * size
    weight = comb(m + 1, 2) * moment + comb(m + 1, 3) * size

    def losses(g):
        c, j = layer_gain(W, g)
        low, high = (g + 2) // 3, m - g
        length = high - low + 1
        return length * c, length * (2 * j + (low + high) * c) // 2

    stop = min(W, 3 * m // 4) + 1
    # For 4g < 3W, L-floor(g/3)-1 is nonnegative.
    cut = max(1, min(stop, (3 * W + 3) // 4))
    for left, right in [(1, cut), (cut, stop)]:
        for a in range(left, min(left + 18, right)):
            count -= progression(a, right, 18, 4, lambda g: losses(g)[0])
            weight -= progression(a, right, 18, 5, lambda g: losses(g)[1])
    return count, weight


@lru_cache(maxsize=128)
def moments_through_index(W):
    # Gaussian binomial numerator product (1-x^(t+i)), i=1,2,3.
    moments = [0, 0, 0]
    for mask in range(8):
        a = mask.bit_count()
        b = sum(i + 1 for i in range(3) if mask >> i & 1)
        stop = (W - b) // a + 1 if a else W + 1
        for start in range(min(6, stop)):
            for j in range(3):
                moments[j] += (-1) ** a * progression(
                    start,
                    stop,
                    6,
                    3 + j,
                    lambda t, j=j, b=b, a=a: t**j * triple_count(W - b - a * t),
                )
    return moments


def source(D, W, M, H):
    """Source dimension at strict cutoff M, total jet cap inactive."""
    V = (M - 1) // D
    assert H >= V >= W
    a, b, c = moments_through_index(W)
    size = triple_count(W)
    a += size * (V - W)
    b += size * (V * (V + 1) - W * (W + 1)) // 2
    c += size * (V * (V + 1) * (2 * V + 1) - W * (W + 1) * (2 * W + 1)) // 6
    return M * ((H + 1) * a - b) - D * ((H + 1) * b - c)


def controls():
    for W in [0, 1, 2, 3, 4, 11, 32, 63, 200, 1005]:
        for m in [1, 6, 15, 32, 159, 1801]:
            assert summed_rank(m, W) == rank(m, W)
        layer, _ = tables(W)
        for V in [W, 2 * W + 5]:
            H, D = 3 * V + 1, 103
            M = V * D + 7
            assert source(D, W, M, H) == sum(
                (M - t * D) * (H + 1 - t) * layer(t) for t in range(V + 1)
            )


def dilation(caps, body):
    return max((a + b - 1) // b for a, b in zip(caps, body, strict=True))


def price(k, A, caps, body):
    assert k * body[0] >= n - A + 1
    return 4 * k**3 * volume(*body) * dilation(caps, body)


def exceptional(k, A, body):
    h, d, w = body
    assert 7 * h < k and h * k >= n - A + 1
    j = h * (2 * d - w) - d * d
    theta = Fraction(k * n, A)
    b1 = 2 * theta + 1
    b2 = b1 + 3 * theta**2
    v2 = 3 * w * w * j + 7 * w**4 // 8
    v1 = 3 * w * j + w**3
    return ceil(
        5 * h + (volume(*body) + v2) * (4 * k**3 + 2 * b2) + v1 * b2 + (2 * h * d - d * d) * b1
    )


def uniform(D, A, profile):
    m, W, H = profile
    V = (m * A - 1) // D
    assert H >= V >= m + W - 1 and max(H, m * A) < P
    layer, population = tables(W)
    assert population(H, V, W) == sum((H + 1 - t) * layer(t) for t in range(V + 1))
    size = sum((m * A - D * t) * (H + 1 - t) * layer(t) for t in range(V + 1))
    R, S = rank(m, W)
    assert (R, S) == summed_rank(m, W)
    surplus = size - n * ((H + 1) * R - S)
    assert surplus > 0

    def strip(x, y, z, r, eta, *, lower=None):
        # A refined partition may start between two multiples of D.
        if lower is None:
            lower = r * D
        assert lower >= 4 * D
        loss = 0
        for i in range(1, min(H // x, V // y, W // z) + 1):
            v = min(V - i * y, (m * A - 1 - i * lower - (i - 1) * eta) // D)
            if v < 0:
                break
            loss += eta * population(H - i * x, v, W - i * z)
        assert 0 < loss < surplus, (profile, x, y, z, r, eta)
        return surplus - loss

    return (H, V, W), surplus, strip


def adaptive(k, A, body, row, low_order=False, *, single_low=False):
    # Caps of the pending product: height interval, upper jet degree, exact
    # derivative index. Delta is in the inclusive interval [left,right].
    h0, h1, pad, w, left, right, m, W, H, i, b = row
    D = k - 1
    # For a single strict factor in the low interval, the contact
    # sum is bounded by 4(delta-D)/3. The local order still drops by i.
    if single_low:
        assert i % 3 == 0 and 4 * D <= left <= right <= 3 * A + D
        slope = 4 * i // 3
        M0 = (m + i * b) * A + slope * D
    else:
        slope = i
        M0 = (m + i * b) * A - i * (A - D)
    V = max(m + i * b + W + pad, (M0 - slope * left - 1) // D)
    assert 0 <= left <= right and max(M0, H) < P
    assert H >= V and H - h1 >= V and V - pad >= m + i * b + W - 1
    assert (M0 - (slope + 1) * right - 1) // D >= W >= w
    costs = []
    for g in range((m + i * b - 1) // i + 1):
        r = m + i * (b - g)
        x, y = summed_rank(r, W)
        u, v = summed_rank(r - g, W - w)
        costs.append(((H + 1) * (x - u) - y + v, u, g))

    # Endpoints of all integer segments on which both source sums are affine.
    margins = []
    for h in (h0, h1):
        local, g = max((c + h * u, g) for c, u, g in costs)
        point = left
        best = None
        while point <= right:
            M = M0 - slope * point
            step = min(((M - 1) % D) // slope, ((M - point - 1) % D) // (slope + 1), right - point)
            for delta in (point, point + step):
                cut = M0 - slope * delta
                size = source(D, W, cut, H) - source(D, W - w, cut - delta, H - h)
                if best is None or size < best[0]:
                    best = size, delta
            point += step + 1
        margin = best[0] - n * local
        assert margin > 0 and local > 0, (row, h, best, g, local)
        margins.append((h, g, best[1], margin))
    print("adaptive", (w, m, i, V), "endpoints", margins)
    if low_order:
        assert h1 == 175 and pad == 10 and w == 4 and (k + 4) * 174 >= n - A + 1
        r = W // 3
        lam = dilation((H + 174 * r, V + 9 * r, W + r), (174, 9, 2))
        return lam * (k + 4) ** 3 * (3 * 4 * (174 * (2 * 9 - 2) - 9**2) + 7 * 2)
    return price(k, A, (H, V, W), body)


def profiles(rate, D, A):
    # Uniform entries (m,W,H) and their corner tests (x,y,z,r[,eta]).
    # Adaptive entries (h0,h1,degree cap,w,left,right,m,W,H,i,b).
    if rate == 4:
        split = 5 * A + D
        assert 10 * D < split < 11 * D
        return (
            (640, 34, 12),
            (640, 34, 12),
            {
                "primary": ((60, 46, 1936), []),
                "early": ((119, 92, 3500), []),
                "mid": ((1800, 1404, 120000), [(2, 2, 6, 4)]),
                "short": (
                    (12000, 9720, 192000),
                    [
                        (229, 9, 3, 9),
                        (155, 23, 3, 23),
                        (227, 4, 4, 4),
                        (191, 8, 4, 8),
                        (175, 9, 4, 9),
                        (165, 9, 4, 10),
                    ],
                ),
                "tall": (
                    (6000, 4710, 5400000),
                    [(2, 2, 5, 6), (2, 2, 5, 4, 2 * D // 3), (11, 11, 4, 11), (146, 10, 4, 11)],
                ),
            },
            [
                (165, 175, 9, 4, 9 * D, 10 * D, 3000, 2520, 12000, 42, 5),
                (146, 175, 10, 4, 10 * D, split, 1440000, 1199100, 36000000000, 71640, 6),
                (146, 175, 10, 4, split, 11 * D, 1440000, 1199100, 36000000000, 68000, 6),
            ],
        )
    if rate == 8:
        return (
            (1150, 46, 18),
            (535, 28, 12),
            {
                "primary": ((61, 58, 2500), []),
                "early": ((121, 118, 5000), []),
                "mid": ((1200, 1180, 45000), []),
                "peel": ((2200, 2112, 220000), [(3, 3, 7, 4)]),
                "short": ((6000, 6060, 112000), [(280, 6, 5, 6)]),
                "tall": ((12000, 11520, 20000000), [(2, 2, 6, 7), (2, 2, 6, 4, D), (2, 2, 5, 14)]),
            },
            [
                (216, 240, 28, 5, 4 * D, 12 * D, 6000, 6300, 15900, 42, 5),
                (240, 280, 28, 5, 4 * D, 12 * D, 6000, 6300, 15900, 37, 5),
                (175, 280, 28, 5, 12 * D, 14 * D, 24000, 23760, 110000000, 1157, 6),
            ],
        )
    assert rate == 16
    return (
        (2200, 85, 24),
        (1300, 48, 12),
        {
            "primary": ((71, 82, 4540), []),
            "early": ((141, 164, 9000), []),
            "mid": ((1800, 2088, 150000), []),
            "peel": ((9000, 10260, 4500000), [(3, 3, 9, 4), (3, 3, 8, 14)]),
            "short": (
                (6000, 7140, 192000),
                [
                    (670, 26, 5, 26),
                    (560, 12, 6, 12),
                    (490, 23, 6, 23),
                    (444, 27, 6, 27),
                    (388, 30, 6, 30),
                    (352, 33, 6, 33),
                    (325, 36, 6, 36),
                    (300, 40, 6, 40),
                    (273, 44, 6, 44),
                    (485, 8, 7, 8),
                ],
            ),
            "tall": ((9000, 10260, 4500000), [(3, 3, 7, 21)]),
        },
        [
            (3, 1300, 48, 8, 4 * D, 9 * D, 3600, 3744, 4500000, 147, 4),
            (3, 1300, 48, 8, 9 * D, 14 * D, 3600, 3744, 4500000, 137, 5),
            (390, 418, 48, 7, 4 * D, 18 * D, 6000, 7620, 20700, 33, 6),
            (418, 485, 48, 7, 4 * D, 18 * D, 6000, 7620, 20700, 30, 6),
            (366, 1300, 18, 7, 18 * D, 19 * D - 1, 168000, 192465, 1680000000, 6648, 6),
            (315, 1300, 48, 7, 19 * D, 21 * D, 24000, 27840, 400000000, 957, 6),
        ],
    )


def check(
    rate,
    A,
    *,
    choose=profiles,
    removal=price,
    local_cut=adaptive,
    exclude_reserved=False,
    direct_price=cost,
    interpolate=uniform,
):
    k = n // rate
    D, gamma = k - 1, A - k + 1
    assert k < A < n
    middle, terminal, standard, extra = choose(rate, D, A)
    bills, strips, judgements = {}, [], []
    print("rate", rate, "agreements", A)
    for name, (profile, corners) in standard.items():
        caps, surplus, strip = interpolate(D, A, profile)
        print("uniform", name, profile, "V", caps[1], "surplus", surplus)
        if name == "primary":
            x, y, z = caps
            base = (x, y, z + 2)
            bills["exceptional"] = exceptional(k, A, base)
            continue
        body = {"early": base, "mid": middle}.get(name, terminal)
        bills[name] = removal(k, A, caps, body)
        if name == "early" or (name == "mid" and rate != 4):
            x, y, z = middle if name == "early" else terminal
            j = (z + 1) // 3
            corners = [(x + 1, 1, 3, 4), (y + 1, y + 1, 3, y + 1), (j, j, z - 1, max(j, 4))]
        for x, y, z, lower, *rest in corners:
            eta = rest[0] if rest else gamma
            judgements.append(strip(x, y, z, lower, eta))
            strips.append((name, x, y, z, lower, eta))
    print("strip checks", len(strips), "smallest margin", min(judgements))
    assert terminal[2] == 12
    for j, row in enumerate(extra):
        body = terminal
        if rate == 16 and row[2] == 18:
            assert row[3] == 7 and row[5] < 19 * D
            body = (1300, 18, 12)
        bills[f"adaptive{j}"] = local_cut(k, A, body, row, rate == 4 and row[2] == 10)

    def intervals(roles, h, d, w, use_adaptive):
        # A narrow eta test is valid up to 4D+3*eta+2, inclusively.
        intervals = []
        for name, x, y, z, lower, eta in strips:
            if name in roles and x <= h and y <= d and z <= w:
                high = P if eta == gamma else 4 * D + 3 * eta + 2
                intervals.append((lower * D, high))
        if use_adaptive:
            for lo, hi, cap, index, left, right, *_ in extra:
                if index == w and lo <= h <= hi and d <= cap:
                    intervals.append((left, right))
        point = max(d, 4) * D
        for left, right in sorted(intervals):
            if left <= point:
                point = max(point, right + 1)
        return point > P

    fixed = bills["exceptional"] + bills["early"] + bills["mid"]
    peak = {"short", "tall"} | {f"adaptive{j}" for j in range(len(extra))}
    final_w = {4: 5, 8: 6, 16: 7}[rate]
    # Verify the rounds on whole products before considering the survivor(s).
    for w in range(final_w + 1, 11):
        hmin = (w + 2) // 3
        stage = {"mid"} if rate == 4 else {"peel"}
        assert intervals(stage, hmin, hmin, w, False) or (rate == 16 and w == 8)
    if rate != 4:
        fixed += bills["peel"]
    if rate == 16:
        for h in range(3, terminal[0] + 1):
            assert intervals({"peel"}, h, min(h, terminal[1]), 8, True)
        for j, row in enumerate(extra):
            if row[3] == 8:
                assert bills[f"adaptive{j}"] <= bills["peel"]
                peak.remove(f"adaptive{j}")
    room = B - fixed
    direct = total = 0
    worst = pair = (0,)
    for w in range(3, final_w + 1):
        for d in range((w + 2) // 3, terminal[1] + 1):
            for h in range(d, terminal[0] + 1):
                total += 1
                # In the complementary quarter case these survivors have
                # already been covered by a separate, tighter removal bill.
                if exclude_reserved and rate == 4 and w == 4 and d >= 10 and h >= 146:
                    continue
                if intervals({"short", "tall"}, h, d, w, True):
                    assert w > final_w - 3
                    continue
                direct += 1
                value = direct_price(k, A, h, d, w)
                worst = max(worst, (value, h, d, w))
                if w <= final_w - 3:
                    pair = max(pair, (value, h, d, w))
    last = max([worst[0], 2 * pair[0]] + [bills[role] for role in peak])
    print("label charges", bills)
    print("direct", direct, "of", total, "worst", worst, "pair bound per factor", pair)
    print("fixed", fixed, "final", last, "slack", room - last)
    assert 0 < last <= room
    print("PASS", rate, n - A + 1)


def adjacent_failure(rate, A):
    """Falsify a one-agreement improvement of these particular profile tests."""
    D = n // rate - 1
    _, _, _, rows = profiles(rate, D, A)
    index, h, g = {4: (1, 146, 6), 8: (2, 280, 5), 16: (4, 366, 6)}[rate]
    lo, hi, cap, w, left, right, m, W, H, i, b = rows[index]
    delta = {4: 5 * A + D, 8: 12 * D, 16: 18 * D}[rate]
    assert lo <= h <= hi and left <= delta <= right and cap * D >= 4 * D
    r = m + i * (b - g)
    x, y = summed_rank(r, W)
    u, v = summed_rank(r - g, W - w)
    M = (m + i * b) * A - i * (A - D + delta)
    margin = (
        source(D, W, M, H)
        - source(D, W - w, M - delta, H - h)
        - n * ((H + 1) * (x - u) - y + v + h * u)
    )
    assert margin < 0, (rate, A, margin)
    print("adjacent fixed profile fails", rate, A, margin)


if __name__ == "__main__":
    controls()
    for parameters in [(4, 486431268), (8, 323163779), (16, 214811215)]:
        check(*parameters)
        adjacent_failure(parameters[0], parameters[1] - 1)
