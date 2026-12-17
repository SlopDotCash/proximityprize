"""Numerical comparisons for contact-deficit.md, assuming a proper Hankel section."""

if __name__ == "__main__":
    import sys as _sys
    if len(_sys.argv) > 1:
        _sys.exit("usage: contact_deficit.py")

from math import ceil

if __package__:
    from . import separant_ladder
    from . import tight_7224 as t
else:
    import separant_ladder
    import tight_7224 as t

D, N, K, R = t.D, t.N, t.pr.K, t.ref.REMAINING
SUPPORT = {
    11: (480000, 355147, 645868, 66492, 2256774),
    12: (480000, 353737, 645868, 66269, 2261364),
}
ROWS = [(11, 24, 22), (11, 25, 18), (11, 26, 12), (11, 27, 0), (12, 22, 8), (12, 23, 0)]


def test(hits, q, U, w, d, e):
    assert (q, w, d) in t.ref.rs.TERMINAL
    spec = SUPPORT[w]
    m, W, v, c, h = spec
    gap = hits - D + 4 - U
    assert 3 * gap >= D and 0 < U < hits - D and 16 * U + 100 < t.pr.B
    assert d > w >= 4 * q and 6 * hits >= N and 10 * (hits - K) >= N
    y, i, j, a, r, l = (t.pr.hl.LinearForm(b + (0,)) for b in t.pr.hl.I)
    x = i + j + a + r
    z = y + x
    bounds = [(0, v), (0, W), (0, W), (0, W), (0, c), (1, min(v // d, W // w, c // q))]
    cuts = [
        z + d * l - v,
        i + 2 * j + 3 * a + 4 * r + w * l - W,
        r + q * l - c,
        3 * z + 2 * x + (3 * d + e) * l - h,
        3 * z + (3 * d + 1) * l - (3 * (m * hits + W + gap) // D),
    ]
    M = t.pr.hl.count(bounds, cuts)
    assert M == t.pr.hl.count(bounds, cuts, k=100003) > 0
    margin = (t.surplus(spec, hits) - 1) // M - gap
    level = 4 * U * (4 * U + 1)
    assert level == (8 * U + 2) * (4 * U - 2 * U)
    graph = (
        separant_ladder.mixed(d - 1, w - 3, [(d, w)])
        if q == 1
        else separant_ladder.ladder(d, w, q)
    )
    high = ceil(graph * (K + 4) ** 3 * (8 * U + 2))
    low = ceil(t.pr.ep.GRAPH * t.pr.ep.phi(d, w, v, W))
    assert margin > 0 and high + low < R
    print(
        "hits, q, w, d, grade increment, margin, charge",
        hits,
        q,
        w,
        d,
        e,
        margin,
        high + low,
        flush=True,
    )
    return high + low


def verify():
    if not __debug__:
        raise RuntimeError("Enable assertions")
    assert (N, D, K, R) == (
        2**30,
        2**29 - 1,
        2**29,
        146759943553630590310599705471681762236,
    )
    # Production arithmetic of the maximal-contact counterexample.
    a = 722360000
    b = 26 * D + 4 - 19 * a
    assert 0 < b < a and b == 233803690
    assert 20 * a + b == 27 * D + a - D + 4
    assert max(21 * D + 4 * a - 4, 11 * (a + D - 1)) < 27 * D
    assert 3 * 25 + 2 * 4 == 83 > max(3 * 27, 5 * 11)
    for q, hits, U, maximum in [
        (1, 722360000, 3500000, 137726748161656664506320319868462650984),
        (2, 722375000, 1800000, 135809033204812459886847806327627759848),
    ]:
        assert max(test(hits, q, U, *row) for row in ROWS) == maximum


if __name__ == "__main__":
    verify()
