"""Half-rate certificate using a cubic variation in derivative weight eight.

Run with assertions enabled. This checks the numerical implications of the
variation inequality, retaining the terminal base-point counts of half_cuts.
"""

if __name__ == "__main__":
    import sys as _sys
    if len(_sys.argv) > 1:
        _sys.exit("usage: variation_half.py")


import json
from fractions import Fraction
from math import ceil

if __package__:
    from . import half_cuts as hc
else:
    import half_cuts as hc

gb, pc = hc.gb, hc.pc
N, K, D, ELL, L3 = hc.N, hc.K, hc.D, hc.ELL, hc.L3
A = 723341383
GRADED = ((2000000, 1461520, 2696000, 271640), (3, 2, 9429800))
QUADRATIC = ((50000, 35863, 67400, 4600), (3, 2, 235750))


def tests():
    """Retain the frequency test at (2,8,2) and change its alternative."""
    gamma = A - D + 4
    allowance = gb.ci.fi.gamma(A, D) + 8
    excess = allowance + 3 * D - 2 * A - 8
    assert 0 < excess < D and 0 < allowance < gamma < D
    assert 2 * A - 3 * D + 8 + excess == allowance
    for key, spec, cuts in gb.tests(A):
        if key == "middle":
            assert (2, 8, 2, allowance, 0, 6) in cuts
        elif key == "graded_linear":
            spec = GRADED
            assert cuts == ((15, 8, 1, gamma, 0, 49),)
        elif key == "quadratic":
            # At d>=13 the ordinary reduction D*d already covers 12D+excess.
            spec = QUADRATIC
            cuts = ((12, 8, 2, gamma, excess, 40),)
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
    if spec == GRADED:
        a = A - 1
        old = source(a)[0] - board.graded_loss(a, D, 15, 8, 1, a - D + 4, 0, 49)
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

    isolated, details = hc.terminal()
    # The large graded support is used only on a last linear factor
    # at precisely (15,8). Charge the two linear supports separately.
    parts = {
        "small": pc.vol(4, v, W) * K2,
        "outside": threefolds(2 * v // ELL, 2 * W // ELL),
        "singular": threefolds(d0, w0),
        "exceptions": (w0 + 1) * N**2,
        "light": deletion(d0, w0, gb.LIGHT),
        "middle": deletion(d0, 11, gb.MIDDLE),
        "linear": deletion(39, 11, gb.LINEAR),
        "graded_linear": deletion(15, 8, GRADED),
        "quadratic": deletion(d0, 8, QUADRATIC),
        "isolated": isolated,
    }
    ceiling = ceil(sum(parts.values()))
    assert min(parts.values()) >= 0 and ceiling <= gb.ih.BUDGET
    aux = {key: auxiliary(spec, cuts) for key, spec, cuts in tests()}
    assert [len(row["tests"]) for row in aux.values()] == [3, 5, 7, 1, 1]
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
