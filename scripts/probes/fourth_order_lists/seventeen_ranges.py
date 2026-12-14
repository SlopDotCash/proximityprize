"""Verify the degree-17 regular population in seventeen-ranges.md."""

if __name__ == "__main__":
    import sys as _sys
    if len(_sys.argv) > 1:
        _sys.exit("usage: seventeen_ranges.py")


from collections import Counter
from fractions import Fraction as F
from math import floor, lcm
from types import SimpleNamespace
from unittest.mock import patch

if __package__:
    from . import eliminant_population as ep
    from . import newton_half as nw
    from . import newton_prices_half as prices
    from . import weighted_curvature as wc
else:
    import eliminant_population as ep
    import newton_half as nw
    import newton_prices_half as prices
    import weighted_curvature as wc

N, K, A = 2**30, 2**29, 722000000
D = K - 1
GAMMA = A - D + 4
SUPPORT = (24615, 18023, 33160, 3342, 116130)
# Lower endpoint of deficit, variance in millionths.
RANGES = (
    (85190000, 0),
    (82740000, 173),
    (78660000, 314),
    (71880000, 548),
    (60650000, 936),
    (44690000, 1487),
    (23990000, 2202),
    (0, 3129),
)
COST = 10673717648212172873668208086846590


def lines():
    """Certify lower intercepts and exact slopes against hit variance."""
    prices.bands()
    assert (nw.N, nw.D, nw.M) == (N, D, 10**8)
    assert not nw.ROWS.keys() & prices.EXTRA.keys()
    rows = {**nw.ROWS, **prices.EXTRA}
    square = F(A, N) ** 2
    out = []
    states = 0
    nw.polygons.cache_clear()
    try:
        with patch.multiple(
            nw,
            LO=A,
            HI=A,
            GAP=0,
            Q=square.numerator,
            DEN=square.denominator,
            SCALE=lcm(*range(1, 15)),
        ):
            for r in range(3, 9):
                for total in range(18 - r):
                    for part in nw.parts(total):
                        if 1 in Counter(part).values():
                            continue
                        assert all(1 <= i <= 7 for i in part)
                        row = rows[r, "".join(map(str, part))]
                        intercept, count = nw.check_row(r, part, row)
                        out.append((intercept, F(row[2] * N, nw.M)))
                        states += count
    finally:
        nw.polygons.cache_clear()
    assert (len(out), states) == (303, 218877)
    print("partitions, states", len(out), states)
    return out


def verify():
    if not __debug__:
        raise RuntimeError("Enable assertions for verification")
    assert (ep.N, ep.D, ep.A) == (N, D, A)
    assert ep.BUDGET == 154095187621958656428822154526901524485
    duals = lines()
    m, W, v, c, C = SUPPORT
    tilt = ((3, 2, C),)
    z, total, weight = ep.hl.dimensions(SimpleNamespace(v=v, W=W, c=c), tilt)
    rank = ep.hl.rank(m, W, v, c, tilt, k=100003)[2]
    surplus = m * A * z - D * total + weight - N * rank
    with wc.parameters(A):
        wc.support(SUPPORT)
        assert wc.p.source(SUPPORT) == (z, rank, surplus)
    box = [(0, 0), (0, W), (0, W), (0, W), (0, c), (0, 0)]
    tuples = wc.h.tc.count(box, [wc.weight - W])
    scale = round(F(7 * z, 9 * tuples))
    assert scale == 19604 and 0 < scale * A < m * N and m + scale < ep.BUDGET
    mass = ep.mass(SUPPORT, 1, 17, 8, 1)[2]
    print("Z, R, S, P, layers", z, rank, surplus, tuples, mass)
    upper = None
    for lower, j in RANGES:
        assert 0 <= lower < GAMMA
        variance = F(j, 10**6)
        if upper is None:
            assert j == 0
            cutoff = m * A
            debit = 0
            gap = None
        else:
            assert lower < upper and 0 < 144 * variance <= 1
            gap = min(b - s * variance for b, s in duals) - upper
            assert gap > 0
            cutoff = (m - 1) * A + floor(N * scale * variance)
            debit = tuples * N * (9 * scale**2 * variance / 14 + F(3 * scale, 12))
        margin = surplus + (cutoff - m * A) * z - debit - (GAMMA - lower) * mass
        assert margin > 0
        print(lower, j, None if gap is None else floor(gap), margin // (m * z))
        upper = lower
    assert upper == 0
    assert 6 * A >= N and 10 * (A - K) >= N and 10000 < K and K + 1300 < ep.BUDGET
    assert max(v, W, 17) < K - 2600
    # H is linear in Y4. Both S P and (P H) d/dY4 increase the
    # degree and weight by at most (16, 5), also for prefix clearing.
    E, G = 17 - 1, 8 + 1 - 4
    assert E > G >= 4 and 36 * E > 25 * G
    phi = F(ep.pc.phi288(E, G, 17, 8, v, W), 288)
    assert phi == F(620795275, 72)
    charge = floor(phi * (K + 80) ** 3)
    cost = len(RANGES) * charge + 14
    assert cost == COST < ep.BUDGET and 1000 * cost < 129 * K**4
    print("mixed degree, per range, total", phi, charge, cost)
    return cost


if __name__ == "__main__":
    verify()
