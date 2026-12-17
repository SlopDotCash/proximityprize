"""Uniform weight-ten comparisons at 722 million hits. See ten-ranges.md."""

if __name__ == "__main__":
    import sys as _sys
    if len(_sys.argv) > 1:
        _sys.exit("usage: ten_ranges.py")


import json
from collections import Counter
from fractions import Fraction as F
from itertools import product
from math import lcm
from pathlib import Path
from unittest.mock import patch

if __package__:
    from . import nine_ranges as nr
    from . import seventeen_ranges as sr
else:
    import nine_ranges as nr
    import seventeen_ranges as sr

N, A, D, K = sr.N, sr.A, sr.D, sr.K
ep, lm = sr.ep, sr.prices.lm
BANDS = {**nr.BANDS, 10: (10, 6, 3, 2, 2, 2, 1, 1, 1, 1)}


def bands():
    """Verify the loss table with all last exponents allowed by weight ten."""
    terms = [
        e
        for e in product(range(11), range(6), range(4), range(3))
        if lm.weight(e) <= 10
    ]
    assert len(terms) == 94
    cols = {f: lm.expand(f) for f in terms}
    for r, band in BANDS.items():
        targets = [e for e in terms if lm.weight(e) == 10 and sum(e) == r]
        assert targets and len(band) == r
        for u, loss in enumerate(band):
            rows = {
                e: [col[e] for f, col in cols.items() if lm.weight(f) > 10 - loss]
                for e in terms
            }
            basis = {}
            for e in terms:
                if lm.weight(e) < 10 - u or (lm.weight(e) == 10 and sum(e) < r):
                    lm.independent(basis, rows[e])
            assert all(not lm.independent(basis, rows[e]) for e in targets)


def source():
    m, W, v, c, C = sr.SUPPORT
    with nr.wc.parameters(A):
        nr.wc.support(sr.SUPPORT)
        Z, R, S = nr.wc.p.source(sr.SUPPORT)
    box = [(0, 0), (0, W), (0, W), (0, W), (0, c), (0, 0)]
    P = nr.wc.h.tc.count(box, [nr.weight - W])
    H = (C - 3 * v) // 2
    X = [
        min(H, (v + 3 * H - m - m * i * (N - A) // (N * 8) - 1) // 4)
        for i in range(1, 9)
    ]
    for i, x in enumerate(X, 1):
        assert x <= H and v + 3 * H - 4 * x > m + F(m * i * (N - A), 8 * N)
    counts = [nr.wc.h.tc.count(box, [nr.weight - W, nr.length - x]) for x in X]
    J = F(9 * P, 7) - F(2, 7) * sum(
        F((17 - 2 * i) * s, 64) for i, s in enumerate(counts, 1)
    )
    L = 3 * P - 2 * counts[-1]
    ell = round(Z / J)
    assert 0 < ell <= m and m + ell < ep.BUDGET
    assert (J, L, ell) == (F(46185155619601491, 224), 423006593031459, 22321)
    print("Z, rank, surplus, tuple count", Z, R, S, P)
    return Z, S, J, L, ell


# Denominator 10^9. Each row omits the common quadratic coefficient 29 M.
EXTRA = {
    (1, 1, 4, 4): [
        8526257961,
        -21414271241,
        325670494,
        20114938,
        979885053,
        0,
        901580060,
    ],
    (1, 1, 1, 1, 3, 3): [
        9075004874,
        -22780989657,
        164361424,
        0,
        640204331,
        0,
        1149138170,
    ],
    (1, 1, 1, 1, 1, 1, 2, 2): [
        8931587648,
        -22240915753,
        99999996,
        0,
        399999995,
        0,
        811000739,
    ],
    (2, 2, 3, 3): [
        8608693966,
        -21752706537,
        538619192,
        155047997,
        678051178,
        113365304,
        699007319,
    ],
    (5, 5): [8457714134, -21302235802, 1380057350, 845562341],
    (1, 1, 1, 4, 4): [
        9254908702,
        -22464175608,
        168435009,
        163129969,
        836870022,
        0,
        1020549338,
    ],
    (1, 1, 1, 1, 1, 3, 3): [
        8472114765,
        -21307047180,
        116098580,
        0,
        604429778,
        0,
        1202369827,
    ],
    (1, 1, 1, 1, 1, 1, 1, 2, 2): [
        9007095982,
        -22056975467,
        83333329,
        0,
        351903510,
        0,
        967379314,
    ],
}


def short():
    """Two sections for both last degrees through total degree fourteen."""
    nw = sr.nw
    assert nw.M == 10**8 and (nw.N, nw.D) == (N, D)
    rows = {**nw.ROWS, **sr.prices.EXTRA}
    square = F(A, N) ** 2
    variance = F(35, 10000)
    endpoint = 87000000
    floors = []
    count = 0
    nw.polygons.cache_clear()
    try:
        with patch.multiple(
            nw,
            LO=A,
            HI=A,
            GAP=2,
            Q=square.numerator,
            DEN=square.denominator,
            LOSS=BANDS,
            SCALE=lcm(*range(1, 12)),
        ):
            for r in range(3, 11):
                for t in range(15 - r):
                    for part in nw.parts(t):
                        if 1 in Counter(part).values():
                            continue
                        key = "".join(map(str, part))
                        r0 = max(a for a in range(3, r + 1) if (a, key) in rows)
                        co = list(rows[r0, key])
                        co[1] += (r - r0) * nw.M
                        B, checks = nw.check_row(r, part, co)
                        floors.append(B - F(co[2] * N, nw.M) * variance - endpoint)
                        count += checks
    finally:
        nw.polygons.cache_clear()
    assert (len(floors), count) == (145, 36914) and min(floors) > 0
    m, W, _, c, _ = sr.SUPPORT
    with nr.wc.parameters(A):
        Z, _, S = nr.wc.p.source(sr.SUPPORT)
    P = nr.wc.h.tc.count(
        [(0, 0), (0, W), (0, W), (0, W), (0, c), (0, 0)], [nr.weight - W]
    )
    scale = round(F(7 * Z, 9 * P))
    assert 0 < scale <= m and variance < F(1, 144)
    layers = ep.mass(sr.SUPPORT, 1, 3, 10, 1)[2]
    gain = (int(N * scale * variance) - A) * Z - P * N * (
        9 * scale**2 * variance / 14 + F(3 * scale, 12)
    )
    margins = [
        (S - (sr.GAMMA - endpoint) * layers) // (m * Z),
        (S + gain - sr.GAMMA * layers) // (m * Z),
    ]
    assert min(margins) > 0
    print(
        "short moment floor, scale, layers, margins",
        int(min(floors)),
        scale,
        layers,
        margins,
        flush=True,
    )


def extended():
    src = source()
    rows = json.loads(Path(nr.__file__).with_suffix(".json").read_text())["moment"]
    prices = {(r, tuple(p)): co for r, p, co in rows}
    for p, (c, s, *values) in EXTRA.items():
        prices[10, p] = [c, s, 29 * nr.M, *values]
    checks = count = 0
    smallest = gap = 10**10
    with patch.multiple(nr, BANDS=BANDS, m=sr.SUPPORT[0]):
        for d in range(3, 22):
            layers = ep.mass(sr.SUPPORT, 1, d, 10, 1)[2]
            maximum = 0
            for r in range(3, min(10, d) + 1):
                for p in nr.parts(d - r):
                    states = nr.data(r, p)
                    co = prices.get((r, p)) or nr.default(p, states)
                    B, Q, tested = nr.row(r, p, co, states)
                    # nr.row uses A-5 at weight nine. Here use A-6.
                    sc = nr.schedule(src, B - 1, Q, layers)
                    assert sc, (d, r, p, B, Q)
                    maximum = max(maximum, len(sc))
                    smallest = min(smallest, *(x[3] for x in sc))
                    gap = min([gap] + [x[2] for x in sc if x[2] is not None])
                    checks += tested
                    count += 1
            print(
                "retained degree, maximum, cumulative partitions and states",
                d,
                maximum,
                count,
                checks,
                flush=True,
            )
            assert maximum <= (7 if d <= 19 else 11)
    print("minimum normalized interpolation and moment floors", smallest, gap)
    assert min(smallest, gap) > 0


def cost(d, q):
    assert 3 <= d <= 21 and q in (1, 2)
    _, W, v, _, _ = sr.SUPPORT
    n = 2 if d <= 14 else 7 if d <= 19 else 11
    E, G = (max(7, d - 1), 7) if q == 1 else (max(11, d), 11)
    return n * (q * (K + 80) ** 3 * ep.pc.phi288(E, G, d, 10, v, W) // 288) + d - 3


def verify():
    if not __debug__:
        raise RuntimeError("Enable assertions")
    assert (N, A, D, K) == (2**30, 722000000, 2**29 - 1, 2**29)
    assert (nr.N, nr.A, nr.D, nr.G) == (N, A, D, sr.GAMMA)
    assert 6 * A >= N and 10 * (A - K) >= N and K > 10000 and K + 1300 < ep.BUDGET
    assert max(sr.SUPPORT) < K - 2600
    bands()
    short()
    extended()
    for d in (14, 18, 21):
        print("costs", d, cost(d, 1), cost(d, 2))
    result = max(cost(d, q) for d in range(3, 22) for q in (1, 2))
    assert result < ep.BUDGET
    return result


if __name__ == "__main__":
    verify()
