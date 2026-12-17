"""Regenerate the ordinary volume half-rate profile in volume-half.md."""

if __name__ == "__main__":
    import sys as _sys
    if len(_sys.argv) > 1:
        _sys.exit("usage: volume_half.py")


import json
from fractions import Fraction
from math import ceil, isqrt

if __package__:
    from . import graded_volume as gv
    from . import half_cuts as hc
else:
    import graded_volume as gv
    import half_cuts as hc

gb, pc = hc.gb, hc.pc
N, K, D, ELL, L3 = hc.N, hc.K, hc.D, hc.ELL, hc.L3
A = 723316930
MIDDLE = ((16000, 11584, 21568, 1520), (3, 2, 75536))
LINEAR = ((64000, 46592, 86272, 8448), (3, 2, 301952))
QUADRATIC = ((2000000, 1436480, 2696000, 186360), (3, 2, 9434880))


def fixed_set(a, h):
    """Bound the signed hit count on a set of size at most h."""
    assert 0 <= 2 * h <= N <= 2 * a and N * D + 1 >= a * a
    return ((2 * a - N) * h + isqrt(4 * h * (N - h) * (N * D + 1 - a * a))) // N


def quadratic_cuts(a):
    gamma = a - D + 4
    freq = gb.ci.fi.gamma(a, D) + 8
    lower = freq + 3 * D - 2 * a - 8
    assert 0 < freq < gamma - 2000000 and N**2 - 10 >= N * (a - D)
    for u, h, upper in ((2000000, 371100000, 533000000), (20000, 375200000, D - 20004)):
        assert 0 < lower < upper <= D - 4 - u
        # K3 and K4 cover the two sides of h_11 = h.
        assert fixed_set(a, h) <= 2 * D - a - 4 - u
        assert upper - h <= 3 * D - 2 * a - 4 - u
        yield (12, 8, 2, gamma - u, lower, 40)
        lower = upper
    yield (12, 8, 2, gamma, lower, 40)


def tests():
    """Follow the half-rate tests with ordinary volume at degree fifteen."""
    for key, spec, cuts in gb.tests(A):
        if key == "middle":
            spec = MIDDLE
            assert (2, 8, 2, gb.ci.fi.gamma(A, D) + 8, 0, 6) in cuts
        if key == "graded_linear":
            continue
        if key == "linear":
            spec = LINEAR
        if key == "quadratic":
            spec = QUADRATIC
            cuts = tuple(quadratic_cuts(A))
        yield key, spec, cuts


def auxiliary(spec, cuts):
    board = gb.Board(*spec)
    m, W, v, c = spec[0]
    assert 0 < 4 * c <= W and max(m * A + W, v + 2 * W + 1, spec[1][2]) < gb.ih.BUDGET
    z, p, u, r = gb.clipped(board, (board.tilt,))
    assert 0 <= r <= m * z and z == board.clipped_count(v, W, c, 0)

    def source(a):
        assert m * a + W < D * v
        extra = gb.tb.correction(board, a)
        return m * a * z - D * p + u - N * r + extra, extra

    free, correction = source(A)
    margins = []
    for cut in cuts:
        d, w, q, gap, excess, mu = cut
        assert 1 <= q and 4 * q <= w <= 4 * d
        assert 0 <= gap < D and excess >= 0 and mu >= 3 * d
        margin = free - board.graded_loss(A, D, *cut)
        assert margin > 0, (spec, cut, margin)
        margins.append((margin, *cut))
    data = {
        "support": spec,
        "jets": z,
        "moment": p,
        "weight_moment": u,
        "rank": r,
        "surplus": free,
        "correction": correction,
        "tests": margins,
        "weakest": min(margins),
    }
    if spec == QUADRATIC:
        a = A - 1
        old = source(a)[0] - board.graded_loss(a, D, *tuple(quadratic_cuts(a))[-1])
        assert old <= 0, old
        data["previous_margin"] = old
    return data


def verify():
    assert (N, K) == (2**30, 2**29) and 6 * A >= N and 10 * (A - K) >= N and K > 10**4
    assert 150 * A + 300 * K * N < N**2 * A and K + 1300 < gb.ih.BUDGET
    primary = gb.ih.primary(A, ELL)
    assert all(
        primary[key] == val for key, val in gb.recount(gb.Board(*gb.PRIMARY)).items()
    )
    _, W, v, _ = gb.PRIMARY[0]
    d0, w0 = v // ELL, W // ELL
    assert (d0, w0) == (93, 51)
    assert max(2 * v, 2 * W, *(max(spec[0][1:3]) for _, spec, _ in tests())) <= K - 2600
    checks = pc.guards(v, W, ELL, 0, (0,))
    B = Fraction(K * N, A)
    K2 = 1 + 2 * B + 4 * B**2
    factor = 4 * L3**3 + K2

    def threefolds(s, t):
        assert s > t >= 4
        phi = pc.ci.second(4, s, t + 1, s, t, s, t)
        return (pc.vol(3, s, t + 1) + phi) * factor + pc.vol(2, s, t) * K2

    def deletion(s, t, spec):
        assert s > t >= 4
        _, weight, total, _ = spec[0]
        return pc.ci.second(4, s, t + 1, s, t, total, weight) * 4 * L3**3

    old, details = hc.terminal()
    isolated = gv.isolated(K, None)
    assert old < isolated and details["cells"] == 111
    four = max(
        (vol * (K + 4) ** 4, d) for vol, d, w in gb.ih.volumes(gb.CAPS) if w == 4
    )
    # A Quadratic deletion drops remaining weight to at most four.
    with_quadratic = deletion(d0, 8, QUADRATIC) + four[0]
    assert 0 < with_quadratic < isolated
    details = {
        "ordinary": ceil(isolated),
        "old": ceil(old),
        "with_quadratic": ceil(with_quadratic),
        "four": (ceil(four[0]), four[1]),
    }
    parts = {
        "small": pc.vol(4, v, W) * K2,
        "outside": threefolds(2 * v // ELL, 2 * W // ELL),
        "singular": threefolds(d0, w0),
        "exceptions": (w0 + 1) * N**2,
        "light": deletion(d0, w0, gb.LIGHT),
        "middle": deletion(d0, 11, MIDDLE),
        "linear": deletion(39, 11, LINEAR),
        "isolated": isolated,
    }
    ceiling = ceil(sum(parts.values()))
    assert min(parts.values()) >= 0 and ceiling <= gb.ih.BUDGET
    aux = {key: auxiliary(spec, cuts) for key, spec, cuts in tests()}
    assert [len(row["tests"]) for row in aux.values()] == [3, 5, 7, 3]
    return {
        "agreements": A,
        "first_failure_floor": N - A + 1,
        "primary": primary,
        "auxiliary": aux,
        "guards": checks,
        "terminal": details,
        "parts": {key: ceil(x) for key, x in parts.items()},
        "ceiling": ceiling,
        "slack": gb.ih.BUDGET - ceiling,
    }


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled")
    print(json.dumps(verify(), sort_keys=True))
