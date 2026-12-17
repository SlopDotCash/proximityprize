"""Simultaneous spacings and a lighter factor. See residual-synthesis.md."""

if __name__ == "__main__":
    import sys as _sys
    if len(_sys.argv) > 1:
        _sys.exit("usage: lighter_factor.py")


import json
from fractions import Fraction as F
from itertools import product
from math import ceil
from pathlib import Path
from unittest.mock import patch

if __package__:
    from . import active_products as ap
    from . import nine_ranges as nr
    from . import ten_ranges as tr
else:
    import active_products as ap
    import nine_ranges as nr
    import ten_ranges as tr

N, A, D, G = nr.N, nr.A, nr.D, nr.G
ep, lm = nr.ep, nr.nm.lm
LOW = {
    2: (2, 1),
    3: (3, 1, 1),
    4: (4, 2, 1, 1),
    5: (5, 2, 1, 1, 1),
    6: (6, 3, 2, 1, 1, 1),
    7: (7, 3, 2, 1, 1, 1, 1),
}
# Retained degree range, curvature, intercept, lower excess, final endpoints.
ROWS = (
    (2, 7, 10, -123000000, 62000000, (G,)),
    (8, 9, 10, 37100000, 123400000, (G,)),
    (10, 11, 12, 63100000, 123400000, (154799615, G)),
    (12, 14, 12, 81600000, 148100000, (174669614, G)),
    (15, 15, 12, 107200000, 158680000, (164222386, 174390508, G)),
)


def bands(w):
    terms = [
        e
        for e in product(range(w + 1), range(w // 2 + 1), range(w // 3 + 1), range(2))
        if lm.weight(e) <= w
    ]
    cols = {e: lm.expand(e) for e in terms}
    for r, band in LOW.items():
        if r > w:
            continue
        target = [e for e in terms if lm.weight(e) == w and sum(e) == r]
        assert target
        for u, loss in enumerate(band):
            rows = {
                e: [v[e] for f, v in cols.items() if lm.weight(f) > w - loss]
                for e in terms
            }
            basis = {}
            for e in terms:
                if lm.weight(e) < w - u or (lm.weight(e) == w and sum(e) < r):
                    lm.independent(basis, rows[e])
            assert all(not lm.independent(basis, rows[e]) for e in target)


def prices():
    raw = json.loads(Path(__file__).with_suffix(".json").read_text())
    cert = {(r, tuple(p)): co for r, p, co in raw}
    assert len(cert) == len(raw) == 233
    with patch.object(nr, "BANDS", LOW):
        for lo, hi, Q, T, _, _ in ROWS:
            cases = checks = 0
            largest = -(10**10)
            for degree in range(lo, hi + 1):
                for r in range(2, min(degree, 7) + 1):
                    for p in nr.parts(degree - r):
                        co = cert.pop((r, p))
                        B, q, count = nr.row(r, p, co, nr.data(r, p))
                        assert q == Q and G - B <= T
                        largest = max(largest, ceil(G - B))
                        cases += 1
                        checks += count
            print("prices", lo, hi, Q, T, cases, checks, largest, flush=True)
    assert not cert


def joint():
    W, v, _, _ = ap.W
    assert (v + 1) * (W + 10) ** 4 < 576 * 10**24
    sw = ap.surplus(ap.W)
    assert sw == 148137523717940591390806672984348394
    for a, b, d, x, expected in [
        (2, 3, 8, 123400000, 196796663),
        (4, 5, 12, 148100000, 191896347),
        (6, 7, 15, 158680000, 193564927),
    ]:
        mass = ep.mass((ap.M, *ap.W), 1, 21 * a + d * b, 8 * a + 5 * b, a + b)[2]
        assert sw // (a * (10**24 + mass)) == expected > G and b * x <= a * G
        print("joint", a, b, d, mass, expected, flush=True)


def verify():
    if not __debug__:
        raise RuntimeError("Run with assertions enabled")
    assert (N, A, D, G) == (2**30, 722000000, 2**29 - 1, 185129093)
    assert ROWS[0][4] < 62881785
    for w in (5, 6, 7):
        bands(w)
    joint()
    prices()
    sp = tr.sr.SUPPORT
    Z, S, J, K, ell = tr.source()
    assert sp == (24615, 18023, 33160, 3342, 116130)
    assert 3 * sp[2] + 15 <= 129200 and 3 * sp[1] <= 70700
    for lo, hi, Q, T, x, ends in ROWS:
        mass = ep.mass(sp, 1, max(3, lo), 5, 1)[2]
        assert 1 <= len(ends) <= 3 and ends[-1] == G
        for y in ends:
            t = min(100000, (x - T) * 10**7 // (N * Q))
            V = F(t, 10**7)
            assert 0 < V <= F(1, 100) and x >= T + Q * N * V
            val = (
                S
                + (int(N * ell * V) - A) * Z
                - N * (J * ell**2 * V / 2 + F(K * ell, 10))
            )
            assert x <= y == min(G, val // mass - 10000) and val > y * mass
            print(
                "retained interval, lower, upper, variance units, floor",
                lo,
                hi,
                x,
                y,
                t,
                (val - y * mass) // (sp[0] * Z),
                flush=True,
            )
            x = y + 1


if __name__ == "__main__":
    verify()
