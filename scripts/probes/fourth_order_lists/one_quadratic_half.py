"""One small weighted section for every W-residual quadratic of weight eight."""

from argparse import ArgumentParser
from fractions import Fraction as Q
from math import ceil, isqrt

if __package__:
    from . import primary_next_half as pn
    from . import quadratic_factors_half as q
else:
    import primary_next_half as pn
    import quadratic_factors_half as q

N, A, D, G = pn.N, pn.A, pn.D, pn.G
SUPPORT = (4200, 3028, 5662, 403, 19820)
# M, upper bound on gap, variance in millionths, mark and weighted floors.
ROWS = (
    (10, 26011730, 2016, 19638, 276842),
    (11, 23283355, 1743, 37889, 199332),
    (12, 20460415, 1513, 16487, 140187),
    (13, 17537909, 1316, 17341, 94492),
    (14, 14510473, 1146, 29710, 60841),
    (15, 11372353, 999, 13177, 36481),
    (16, 8117506, 870, 36061, 19667),
    (17, 4742081, 757, 48527, 9894),
    (18, 1249237, 658, 19498, 5954),
)


def replay():
    """Repeat the mark prices, W thresholds, signed source and width comparisons."""
    assert (N, D, A, G) == (2**30, 2**29 - 1, 723050000, 186179093)
    assert (q.N, q.D, q.A, q.h.A, q.h.gamma) == (N, D, A, A, G)
    assert q.h.alpha == Q(A, N) and q.PRICE == Q(685, 100000)
    assert pn.LOW[2, 8] == 12 and pn.TOP[2, 8] == 20
    assert {M for M, *_ in ROWS} == set(range(10, 19))
    assert 4 * pn.EXCESS[2, 8] > D and pn.EXCESS[2, 8] == pn.excess(12, 8, 2)
    q.local()
    q.wc.support(SUPPORT)
    m, W, v, c, _ = SUPPORT
    z, t, u, rank, cost = pn.source(SUPPORT)
    assert (z, t, u, rank) == (
        604107888072464, 2062883387824913278, 1430426963010577679, 671745185678342955,
    )
    box = [(0, 0), (0, W), (0, W), (0, W), (0, c), (0, 0)]
    tuples = q.h.tc.count(box, [q.wc.weight - W])
    ell = round(Q(7 * z, 9 * tuples))
    assert (tuples, ell) == (140002831291, 3356)
    assert 0 < ell * A < m * N and m + ell < pn.B
    print("jets, total, weight, rank, tuples, scale", z, t, u, rank, tuples, ell)
    for M, gap, units, mf, wf in ROWS:
        d, grade = M + 2, 3 * M + 10
        low = pn.threshold(d, 8, 2, (4 * d + 1, 4), grade)
        assert 0 < gap == G - ceil(low) <= G - pn.EXCESS[2, 8]
        V = Q(units, 10**6)
        root = Q(1 + isqrt(units), 1000)
        assert 0 < V < root**2 < 1
        mark = 2 * D - 8 + G - gap - Q(3 * A, 2) - N * (M * q.PRICE + (3 * M + 5) * V)
        cutoff = (m - 1) * A + int(N * ell * V)
        debit = tuples * N * (9 * ell**2 * V / 14 + 3 * ell * root)
        loss = q.h.loss(SUPPORT, (d, 8, 2, grade), cutoff=cutoff)
        weighted = cutoff * z - cost - debit - loss
        assert (mark // 1, weighted // (m * z)) == (mf, wf) and min(mf, wf) > 0
        print("M, gap, units, root, cutoff, loss, floors", M, gap, units, root, cutoff, loss, mf, wf)
    assert max(v, W) < pn.K - 2600
    assert pn.GRAPH == Q(8 * (pn.K + 80) ** 3, 3)
    count = ceil(pn.ep.phi(20, 8, v, W) * pn.GRAPH) + 18
    prior = ceil(pn.ep.phi(20, 8, 1035264, 553728) * pn.GRAPH) + 18
    assert 182 * count < prior and count == 2718439551285036418786004384514066
    assert prior == 497104730640977235726007003980496914
    assert pn.DISCARDED + count == 1273529806090821234938597858070471615 < pn.B
    print("new, previous same filtration, including earlier charges", count, prior, pn.DISCARDED + count)


if __name__ == "__main__":
    ArgumentParser(description=__doc__, allow_abbrev=False).parse_args()
    if not __debug__:
        raise RuntimeError("Enable assertions")
    with q.wc.parameters(A):
        replay()
