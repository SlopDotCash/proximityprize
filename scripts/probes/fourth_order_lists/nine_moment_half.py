"""Half-rate deletion comparisons at 723075000. See nine-moment-half.md."""

if __name__ == "__main__":
    import sys as _sys
    if len(_sys.argv) > 1:
        _sys.exit("usage: nine_moment_half.py")


import json
from collections import Counter
from fractions import Fraction as Q
from itertools import product
from pathlib import Path
from unittest.mock import patch

if __package__:
    from . import repriced_half as prior
else:
    import repriced_half as prior

sh, wc, h, p, hh = prior.sh, prior.wc, prior.h, prior.p, prior.hh
D, N, lm = prior.D, prior.N, p.lm
A = 723075000
G = A - D + 4
M = 10**10
U, E = 20000000, 900000000
MOMENT = Q(45420, 100000)
LINEAR = prior.prices.L
SMALL = tuple(x // 2 for x in LINEAR)
ALT = (256000, 184320, 345088, 28400, 1208320)
INHERITED = ((16, 8, 1), (19, 8, 1), (7, 10, 1), (8, 10, 1), (18, 8, 2), (7, 10, 2))
ADDED = (
    (18, 8, 1),
    (20, 8, 1),
    (9, 10, 1),
    (13, 9, 2),
    (14, 9, 2),
    (19, 8, 2),
    (8, 10, 2),
)


def profile(d, w, q, mu):
    """Return the numerator support, contact centre and divisor used by signed_half."""
    if (d, w, q) in INHERITED:
        return prior.profile(d, w, q, mu)
    assert (d, w, q) in ADDED
    if q == 1:
        if w == 10:
            return (5008000, 3100000, 570000, 23975000), 7, 2
        if d == 18:
            return (5027500, 3930300, 771300, 23940100), 14, 2
        return (5035500, 3894300, 771300, 23820100), 15, 2
    if w == 8:
        return (5050000, 3770000, 408000, 24000000), 14, 14
    if w == 10:
        return (5008000, 3371000, 405000, 23975000), 7, 20
    if d == 13 and mu >= 48:
        return (5038000, 3460000, 440000, 23800000), 10, 20
    return (5030000, 3490000, 440000, 23840000), d - 3, 20


def signed():
    """Recompute every contact at the reference price, then shift the floor."""
    tests = contacts = 0
    for reference, rows, expected in (
        (723080000, ADDED, 10991),
        (723120000, INHERITED, 63526),
    ):
        floors = []
        with patch.multiple(sh, A=reference, G=reference - D + 4):
            for d, w, q in rows:
                margins = []
                for mu in range(max(3 * d, 15), min(5 * d, 3 * d + 2 * w) + 1):
                    spec = profile(d, w, q, mu)
                    with patch.object(sh, "profile", return_value=spec):
                        floor, grade, g, alpha, b = sh.compare(d, w, q, mu)
                    (m, W, c, C), j, scale = spec
                    assert grade == mu and b == m // scale + j * alpha
                    wc.support(
                        (b, W // scale, 6800000 // scale, c // scale, C // scale)
                    )
                    margins.append((floor + A - reference, mu, g))
                    tests += 1
                    contacts += d + w + 1
                print("signed", d, w, q, min(margins), flush=True)
                floors.append(min(margins)[0])
        assert min(floors) == expected > 0
    assert (tests, contacts) == (223, 5247)
    print("signed grades and contacts", tests, contacts)


BANDS = {
    3: (3, 2, 1),
    4: (4, 2, 1, 1),
    5: (5, 3, 2, 1, 1),
    6: (6, 3, 2, 1, 1, 1),
    7: (7, 4, 2, 2, 1, 1, 1),
    8: (8, 4, 3, 2, 1, 1, 1, 1),
    9: (9, 5, 3, 2, 2, 1, 1, 1, 1),
}


def bands(last=1):
    """Check each forbidden-row span with sponsor-safe rational pivots."""
    assert last in (1, 2)
    terms = [
        e
        for e in product(range(10), range(5), range(4), range(last + 1))
        if lm.weight(e) <= 9
    ]
    columns = {e: lm.expand(e) for e in terms}
    for r, band in BANDS.items():
        targets = [e for e in terms if lm.weight(e) == 9 and sum(e) == r]
        assert (
            targets
            and r == len(band) == band[0]
            and tuple(sorted(band, reverse=True)) == band
        )
        for u, loss in enumerate(band):

            def row(e, loss=loss):
                return [
                    col[e] for f, col in columns.items() if lm.weight(f) >= 10 - loss
                ]

            basis = {}
            for e in terms:
                if lm.weight(e) < 9 - u or (lm.weight(e) == 9 and sum(e) < r):
                    lm.independent(basis, row(e))
            assert all(not lm.independent(basis, row(e)) for e in targets)


def local(r, m, lam, d, pairs, weights):
    """Verify the full quadratic on [0,1] at every integral contact."""
    c, s, q, w = weights[:4]
    charges = list(zip(pairs, weights[4 : 4 + len(pairs)], strict=True))
    vs = weights[4 + len(pairs) :]
    band = BANDS[r] + (0,) * (m + 1)
    count = 0
    ix = range(len(d))
    states = [
        [(a, b) for a in range(t + 1) for b in range(min(a, t - a) + 1)] for t in d
    ]
    for state in product(*states):
        a = [i for i, _ in state]
        b = [j for _, j in state]
        x = sum(lam[i] * a[i] for i in ix)
        y = sum(lam[i] * b[i] for i in ix)
        threshold = [m - lam[i] * (d[i] - a[i] - b[i]) for i in ix]
        linear = s + sum(vs[i] * a[i] for i in ix)
        base = c + sum(
            u * (a[i] * a[j] + b[i] * b[j] - (i == j) * a[i]) for (i, j), u in charges
        )
        for h0 in range(r + 1):
            top = min(
                x + h0 + r - band[h0 + x],
                x + y + 2 * h0 + r - min(u + band[u] for u in range(h0, h0 + y + 1)),
                m + r + h0 - band[h0],
            )
            assert top >= 0 and (h0 < r or top == x + h0 + r)
            for g in range(top + 1):
                intercept = base + (M + w) * h0
                if h0 == 0:
                    intercept += sum(
                        u for (i, j), u in charges if i == j and g > threshold[i]
                    )
                slope = linear - M * g
                assert intercept >= 0 and intercept + slope + q >= 0
                if -2 * q < slope < 0:
                    assert slope**2 <= 4 * q * intercept
                count += 1
    return count


def moment(agreements=A, last=1):
    """Exhaust the remaining multiplicity partitions and sum the dual costs."""
    bands(last)
    rows = json.loads(Path(__file__).with_suffix(".json").read_text())
    data = {(r, tuple(part)): weights for r, part, weights in rows}
    assert len(rows) == len(data) == 189
    count = 0
    margins = []
    for r in range(3, 10):
        for m in range(16 - r):
            for part in lm.partitions(m):
                groups = Counter(part)
                if any(t < 2 for t in groups.values()):
                    continue
                assert sum(part) == m and sorted(part) == list(part)
                lam, d = list(groups), list(groups.values())
                ix = range(len(d))
                pairs = [(i, j) for i in ix for j in ix if i <= j]
                weights = data.pop((r, part))
                assert len(weights) == 4 + len(pairs) + len(d)
                assert all(
                    type(x) is int and (i == 1 or x >= 0) for i, x in enumerate(weights)
                )
                c, s, q, w = weights[:4]
                us = weights[4 : 4 + len(pairs)]
                vs = weights[4 + len(pairs) :]
                cost = (
                    c * N + s * agreements + q * MOMENT * N + w * ((15 - r - m) * D + E)
                )
                cost += sum(v * t * D for v, t in zip(vs, d, strict=True))
                price = list(vs)
                for (i, j), u in zip(pairs, us, strict=True):
                    cost += u * d[i] * (d[j] - (i == j)) * D
                    price[i] += u * (d[j] - (i == j))
                    price[j] += u * (d[i] - (i == j))
                assert all(price[i] <= (M + w) * lam[i] for i in ix)
                margin = M * ((r + m - 1) * D + agreements - 5 - U) - cost
                margins.append((margin // M, r, part))
                count += local(r, m, lam, d, pairs, weights)
    assert not data and count == 251231 and len(margins) == 189
    target = {(A, 1): 47486037, (723060000, 2): 47145362}
    assert min(margins) == (target[agreements, last], 3, (3, 3, 3, 3))
    print(
        "moment partitions, local states, minimum",
        len(margins),
        count,
        min(margins),
        flush=True,
    )


def nine():
    assert 4 < G - U < G < D and SMALL == prior.seventeen_linear.SMALL
    wc.support(SMALL)
    cell = (10, 9, 1, 30)
    h.compare(SMALL, cell, allowance=G - U)
    wc.weighted(SMALL, cell, MOMENT - h.alpha**2)
    for d in range(10, 16):
        h.compare(SMALL, (d, 9, 1, 3 * d), excess=(15 - d) * D + E)
    pay = prior.seventeen_linear.charge
    cost = 2 * pay(SMALL, 15, 9) + 12
    cap = pay(LINEAR, 39, 11)
    assert cost == 5154097570922994809328544500449280012 < cap
    print("weight nine and available", cost, cap)


def ordinary():
    eta = p.gb.ci.fi.gamma(A, D) + 8
    assert 0 < 2 * (3 * A - 4 * D + 8) <= eta < G < D
    for spec in (
        hh.LIGHT,
        h.specs["light"],
        hh.MIDDLE,
        ALT,
        h.specs["adaptive"],
        LINEAR,
    ):
        wc.support(spec)
    h.compare(hh.LIGHT, (3, 12, 2, 15))
    h.compare(hh.LIGHT, (4, 12, 1, 12))
    h.compare(h.specs["light"], (1, 4, 1, 3), allowance=4)
    h.compare(hh.MIDDLE, (40, 4, 1, 120))
    h.compare(hh.MIDDLE, (2, 8, 2, 6), allowance=eta)
    h.compare(hh.MIDDLE, (15, 9, 2, 45))
    assert ALT[1:3] == hh.MIDDLE[1:3] and 26 * G - 9 * D == 9468219
    h.compare(ALT, (9, 10, 2, 27), slope=Q(9, 26))
    h.compare(hh.MIDDLE, (7, 11, 2, 21))
    h.compare(h.specs["adaptive"], (20, 8, 2, 60))
    for d, w in ((24, 7), (21, 8), (16, 9), (10, 10), (6, 11)):
        h.compare(LINEAR, (d, w, 1, 3 * d))


def covariance():
    wc.cov.local()
    wc.cov.split()
    alpha = h.alpha
    c0 = (3 * A + 7) // 8
    base = 2 * D - 8 + G - (3 * A + 1) // 2
    mid = N // 2
    assert D - c0 - Q(3, 8) * A < 0 and Q(4, 3) * alpha < 1 < Q(3, 2) * alpha
    assert 3 * mid // 2 == Q(4, 3) * mid + Q(N, 12) and 16 + 8 - Q(3, 2) <= 23
    sp = h.specs["adaptive"]
    assert sp == tuple(4 * x for x in wc.ADAPTIVE)
    params = (
        (19700000, 750),
        (17300000, 620),
        (15400000, 490),
        (12300000, 395),
        (9700000, 319),
    )
    for degree, (gap, units) in enumerate(params, 10):
        assert 0 < gap < G
        variance = Q(units, 10**6)
        a = (
            base
            + degree * (D - c0)
            + mid
            - gap
            - alpha * (Q(3 * N * degree, 8) + 3 * mid // 2)
        ) / N
        b = 1 - Q(5, 4) * alpha
        assert min(a, b) > 0
        assert a * a > variance * Q((5 * degree) ** 2, 256)
        assert 2 * a * b > variance * Q(5 * 23, 4)
        cell = degree + 2, 8, 2, 3 * degree + 10
        h.compare(sp, cell, allowance=G - gap)
        wc.weighted(sp, cell, variance)


def branches():
    moment()
    with wc.parameters(A):
        ordinary()
        covariance()
        nine()
    with patch.multiple(wc, GAP=15200000, MOMENT=Q(45405, 100000)):
        high = wc.retained(A)
    assert high == 601901635468271523908032247173255026
    return high


def verify():
    """Return the retained degree-sixteen allowance excluding low contact."""
    if not __debug__:
        raise RuntimeError("Enable assertions")
    counter = prior.prices.cached_counter()
    with (
        patch.object(h.tc, "count", counter),
        patch.object(sh.triangular_profiles, "count", counter),
    ):
        high = branches()
        with wc.parameters(A):
            signed()
    return high


if __name__ == "__main__":
    verify()
