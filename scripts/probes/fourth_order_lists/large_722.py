"""Exact half-rate list ceiling at 722000000 hits using the single-factor ladder."""

from math import floor

if __package__:
    from . import residual_synthesis as rs
    from . import separant_ladder as sl
else:
    import residual_synthesis as rs
    import separant_ladder as sl


def verify():
    if not __debug__:
        raise RuntimeError("Enable assertions")
    assert rs.ap.A == 722000000
    assert rs.K == 2**29 and rs.ap.N == 2 * rs.K
    assert len(rs.TERMINAL) == 268
    maxima = {}
    for q, w, d in rs.TERMINAL:
        assert 1 <= q <= 3 and d >= w >= 4 * q and d <= 49
        value = sl.mixed(d - 1, w - 3, [(d, w)]) if q == 1 else sl.ladder(d, w, q)
        maxima[q] = max(maxima.get(q, (0, 0, 0)), (value, d, w))
    assert {q: (4 * v, d, w) for q, (v, d, w) in maxima.items()} == {
        1: (455328, 28, 15),
        2: (882432, 28, 15),
        3: (1027299, 28, 15),
    }
    removed = rs.ep.BUDGET + 1 - rs.REMAINING
    assert removed == rs.BASE + 854248302679247313960229538420326400
    isolated = floor((rs.K + 4)**4 * max(maxima.values())[0])
    total = removed + isolated
    assert rs.ep.BUDGET < total and 2**261 < total * 2**128 < 2**262
    print("removed, isolated, total, prime floor", removed, isolated, total, total * 2**128)
    print("first failure at least", rs.ap.N - rs.ap.A + 1)


if __name__ == "__main__":
    import argparse

    argparse.ArgumentParser(description=__doc__, allow_abbrev=False).parse_args()
    verify()
