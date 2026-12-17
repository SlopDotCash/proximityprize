"""Reproduce the simultaneous order and support calculation in mca-partial-restoration.md."""

from fractions import Fraction as Q
from functools import cache
from itertools import combinations_with_replacement
from math import ceil

import probe_mca_full_variations as p
from probe_mca_full_variations import B, D, dot, dp, k, n

if not __debug__:
    raise RuntimeError("assertions required")

A = 728885000
H = 5088
P = (H, 157, 67, 198, 37, 61)
gamma = A - D
tau = Q(n * k, A)
c2 = 3 * tau**2 + 2 * tau + 1
# Each entry lists w, both endpoints, test type, m, a, V, W, L, F.
profiles = [
    p.profiles[0],
    p.profiles[1],
    (4, 2, 14, 1, 4000, 35000000, 5440, 2560, 660, 6840),
    (4, 15, 15, 1, 4531, 80000000, 6112, 2986, 630, 7784),
    (4, 16, 27, 0, 4000, 70000000, 5440, 2840, 720, 0),
    p.profiles[4],
    (5, 16, 16, 0, 6472, 80000000, 8763, 4427, 1340, 0),
    (5, 17, 27, 0, 3500, 15000000, 4760, 2397, 735, 0),
    p.profiles[6],
    (6, 16, 16, 0, 6026, 6500000, 8141, 3712, 1127, 0),
    (6, 17, 27, 0, 2000, 2700000, 2720, 1220, 360, 0),
    (7, 3, 11, 0, 3600, 6000000, 4896, 1764, 720, 0),
    p.profiles[9],
]
adjustments = {6: (9, 0), 9: (1, 9), 11: (0, 22)}


def terminal():
    seen = set()
    minima = []
    count = 0
    for i, prof in enumerate(profiles):
        w, lo, hi = prof[:3]
        for d in range(lo, hi + 1):
            assert (w, d) not in seen
            seen.add((w, d))
        u, v = adjustments.get(i, (0, 0))
        data = list(p.records(*prof, marks=A, theta_drop=u, intercept_drop=v))
        assert all(x[-2] > 0 and x[-1] > 0 for x in data)
        count += len(data)
        worst = min(data, key=lambda x: Q(x[-2], x[-1]))
        minima.append(worst[-2] // worst[-1])
        if i == 6:
            assert worst[-2] > 110 * worst[-1]
            assert worst[-2] < 111 * worst[-1]
        print("terminal", i, len(data), minima[-1], worst[:5], worst[-2:], flush=True)
    assert seen == {
        (w, d) for w in range(3, 9) for d in range((w + 2) // 3, 28 if w < 7 else 12)
    }
    print("comparisons", count, "minimum", min(minima))
    assert count == 41820
    assert minima == [
        22145,
        96628,
        161006,
        16429,
        94203,
        142777,
        110,
        79124,
        99795,
        1163,
        20181,
        6152,
        354636,
    ]


def primary():
    assert (116 * A - 1) // D == 157
    N, J, R = [
        (H + 1) * a - b
        for a, b in zip(*dp.costs(67, 18, 37, 30, 61, m=116, V=157, Fcap=198))
    ]
    net = 116 * A * N - D * J - n * R
    print("primary", N, J, R, net)
    assert net == 34558782465688


@cache
def raw(m, a, w, l, u):
    v = (m * A - 1) // D
    f = 171 * m // 100
    shape = (a, v, w, l, u, f)
    N, J = dp.br.moments(*shape)
    R = dp.br.rank(m, *shape)
    net = m * A * N - D * J - n * R
    U = (a, v, w, f, u or (w + l + 1) // 2, w)
    dp.chamber(U)
    print("space", m, U, l, N, J, R, net)
    return U, net, N


def auxiliary(shape, h, d, e, skip=0):
    """Tightening begins at division skip+1. Dropping the fifth cap overcounts losses."""
    m, a, w, l, _ = shape
    U, net, N = raw(*shape)
    _, v, _, f, *_ = U
    loss = sum(
        dp.debt(
            a - i * h,
            (m * A - 1 - i * d * D - (i - skip - 1) * gamma) // D,
            w - i * e,
            l - i,
            f - i * max(d, 2 * ((e + 2) // 3)),
        )
        for i in range(skip + 1, min(a // h, v // d, w // e, l) + 1)
    )
    b = ceil(Q(net - gamma * loss, N * gamma))
    margin = net - gamma * (loss + (b - 1) * N)
    print("orders", h, d, e, skip, loss, b, margin)
    assert b > skip and 0 < margin <= N * gamma
    return U, b


# Auxiliary height per order, index cap per thousand, lower corner, embedding.
small_rows = [
    (20, 570, 1000, 1, 3, (H, 157, 9)),
    (150, 600, 1, 28, 3, (999, 157, 9)),
    (150, 570, 3, 3, 9, (999, 27, 9)),
    (320, 570, 3, 12, 7, (999, 27, 8)),
    (150, 570, 4, 4, 10, (H, 157, 15)),
    (150, 570, 6, 6, 16, (H, 157, 25)),
    (100, 570, 9, 9, 26, (H, 157, 33)),
]


def pool():
    prices = [p.lower(H, 157, 69, marks=A)]
    for i, (hh, w, h, d, e, b) in enumerate(small_rows):
        U, mu = auxiliary((4000, 4000 * hh, 4 * w, 600, None), h, d, e)
        prices.append(p.unit(b, U, mu, i >= 4, marks=A, surface_factor=c2))
    mx = p.maximum(*prices)
    print("pool", *map(ceil, mx))
    return mx


def ends():
    fees = [p.fee(*x, marks=A) for x in profiles]
    print("fees", p.frozen(A), *fees)
    for t in range(3):
        for inds in combinations_with_replacement(range(len(fees)), t):
            w = sum(profiles[j][0] for j in inds)
            if w <= 8:
                yield w, inds, sum(fees[j] for j in inds)


def shifted(b, U, mu, t):
    """S=20. Spend the generic product of the two orders. Charge both jump loci."""
    j = ceil(Q(t * t, mu))
    assert j <= t < mu and j * mu >= t * t
    assert all(
        r * (max(mu - t * r, 0) + j * (r - 1)) >= mu - t for r in range(1, mu + 1)
    )
    W = [x - (t - j) * y for x, y in zip(U, (3300, 110, 60, 110, 2, 3), strict=True)]
    W[5] = min(W[5], W[2])
    W[4] = min(W[4], (2 * W[5] + 2) // 3)
    W[5] = max(W[5], (3 * W[4] + 1) // 2)
    W[2] = max(W[2], W[5])
    dp.chamber(W)
    E = (b[0], b[1], b[2] + 2)
    graph = p.scale(Q((k + 4) ** 3, mu - t), dp.projected(b, tuple(W)))
    side = p.scale(
        2 * c2,
        tuple(
            dp.mix(e, U[:3], E, E, E) + dp.mix(e, U[:3], U[:3], E, E)
            for e in [(1, 0, 0), (0, 1, 0), (0, 0, 1)]
        ),
    )
    ans = p.plus(graph, side + (0, 0, 0))
    assert min(ans) > 0
    return ans


def groups():
    yield (0, 0), (0, 0, 0), [(0, 0, 0)], P[:2]
    for lo, hi in [
        (34, 45),
        (46, 52),
        (53, 56),
        (57, 59),
        (60, 62),
        (63, 64),
        (65, 67),
    ]:
        d = (lo + 2) // 3
        for mode in ["ordinary"] if hi < 60 else ["short", "low", "high"]:
            h0 = 3300 if mode in ("low", "high") else d
            h = 3299 if mode == "short" else H
            b = (h, 157, hi) + (P[3:] if hi >= 60 else ())
            if mode == "low":
                b = (h, 130, hi, 109 + hi, 37, 61)
            cap = (h, 109 if mode == "low" else 157)
            skip = 20 if mode == "high" else 0
            U, mu = auxiliary(
                (8000, 336000, 4560, 1240, 2480), h0, 110 if skip else d, lo, skip
            )
            if skip:
                assert 7 * h < k and (h - 1) * k >= n - A + 1
                dp.recurrence(b)
                prices = [shifted(b, U, mu, t) for t in range(skip + 1)]
            else:
                prices = [p.unit(b, U, mu, True, marks=A, surface_factor=c2)]
            yield (lo, hi), b, prices, cap


def solve():
    primary()
    mx = pool()
    tail = list(ends())
    frozen = p.frozen(A)
    reserve = 1237673240533611102117169693745037253
    assert reserve <= mx[2] < reserve + 1
    res = []
    for (lo, hi), b, prices, cap in groups():
        cases = []
        before = 0
        for e in range(lo, hi + 1):
            for t, pr in enumerate(prices):
                base = (
                    1000 * H
                    + frozen
                    + dot(P[:2], mx[:2])
                    + sum(
                        z * max(x - y, 0)
                        for z, x, y in zip(cap, pr[:2], mx[:2], strict=True)
                    )
                    + e * pr[2]
                    + dot(b[3:], pr[3:])
                )
                before = max(before, ceil(base + (67 - e) * mx[2]))
                for w, inds, fee in tail:
                    if e + w <= 67:
                        assert fee <= reserve * w + (
                            10939908 * 10**30 if e <= 62 else 0
                        )
                        cases.append(
                            (ceil(base + (67 - e - w) * mx[2]) + fee, e, t, inds)
                        )
        assert before <= (141317729 if hi <= 62 else 147426355) * 10**30
        print("group", lo, hi, cap, before, len(cases), max(cases), flush=True)
        res.extend(cases)
    print("all", len(res), max(res), B - max(res)[0])
    assert len(res) == 2279
    assert max(res) == (152257636620389216641738357894558960250, 59, 0, (9,))
    assert B - max(res)[0] == 1837551001569439787083796632342564235
    assert n + 1 - A == 344856825


if __name__ == "__main__":
    solve()
    terminal()
