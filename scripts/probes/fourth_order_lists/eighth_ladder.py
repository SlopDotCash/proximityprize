"""Regenerate the eighth-rate list certificate in eighth-ladder.md."""

if __name__ == "__main__":
    import sys as _sys
    if len(_sys.argv) > 1:
        _sys.exit("usage: eighth_ladder.py")


import json
from fractions import Fraction
from functools import cache
from math import ceil

if __package__:
    from . import separant_ladder as ladder
    from .primary_multiplicity import guards
else:
    import separant_ladder as ladder
    from primary_multiplicity import guards

pc = ladder.pc
N = pc.N
K = N // 8
D = K - 1
PRIMARY = (2352, 2822, 5412, 447)
ELL = 27
RATIO = Fraction(11, 20)
SMALL = (10500, 12600, 24360, 1932)
LARGE = (180000, 216540, 417600, 33300)
CAPS = (
    (68, 66, 64, 62, 60, 58, 56, 53, 51, 48, 45, 41, 37, 32, 26, 19, 11),
    (60, 57, 55, 53, 50, 47, 44, 40, 36, 31, 25, 18, 11),
    (49, 46, 43, 39, 35, 30, 24, 17, 9),
    (31, 26, 20, 13, 6),
)
CUTS = ((31, 17, 2), (34, 16, 3), (28, 17, 3), (23, 18, 3))


def refine(A, cells):
    """Test the four additional boundaries and cap the large deletions."""
    board, data = pc.low.auxiliary(LARGE, A, D)
    m, W, v, c = LARGE
    u = (m * A + W) // D + 1
    assert W < u <= v
    count = board.count(v, W, c) - board.count(v - 1, W, c)
    refund = count * (v - u + 1) * (D * (u + v) - 2 * (m * A + W)) // 2
    surplus = data["surplus"] + refund
    margins = [
        pc.low.tangent.test(board, A, D, surplus, cut, "ordinary", A - D + 4)["margin"]
        for cut in CUTS
    ]
    assert min(margins) > 0
    data.update(start=u, refund=refund, refunded=surplus, margins=margins)
    removed = {
        (d, w, q)
        for d, w, q in cells
        if any(d >= a and w >= b and q >= j for a, b, j in CUTS)
    }
    caps = tuple(map(max, zip(*removed, strict=True)))
    return sorted(set(cells) - removed), data, caps


def charge(A, cells, large_caps):
    _, W, v, c = PRIMARY
    d0, w0, q0 = v // ELL, W // ELL, c // ELL
    split = 44
    dmax = 50
    dm, wm, qm = map(max, zip(*cells, strict=True))
    assert dm <= d0 and wm <= split < w0 and qm <= q0
    checks = guards(v, W, ELL, dmax, (*range(wm + 1), split + 1), RATIO)
    B = Fraction(K * N, A)
    K2 = 4 * B**2 + 2 * B + 1
    K3 = 8 * B**3 + K2

    @cache
    def outside(d, w):
        x, y = v - ELL * d, W - ELL * w
        V, T = 2 * x // ELL, 2 * y // ELL
        assert 24 * V >= 25 * (T + 1) and x >= y
        phi = Fraction(pc.phi288(V, T + 1, V, T, V, T), 288)
        assert phi == pc.ci.second(4, V, T + 1, V, T, V, T)
        return (
            pc.vol(4, x, y) * K2,
            pc.vol(3, V, T) * K3,
            RATIO * phi * (Fraction(8, 3) * B**3 + K2),
        )

    @cache
    def deletion(d, w, support):
        return pc.sc.deletion(d, w, support[2], support[1]) * (K + 4) ** 3

    def branch(heavy):
        t = w0 if heavy else split
        assert d0 - 1 >= t - 4 >= 1
        singular = pc.ci.second(4, d0 - 1, t - 4, d0, t, d0 - 1, t - 4) * K3
        low = pc.sc.deletion(d0, t, v, W) * B**3 / (ELL - 1)
        a, b, j = large_caps

        def price(d, w, q):
            off = outside(min(d, dmax), split + 1 if heavy else w)
            small = deletion(d0 - d, t - w, SMALL)
            large = deletion(a, b, LARGE) if q < j else 0
            terminal = ladder.partitions(d, w, q) * (K + 4) ** 4 if q else 0
            parts = (*off, singular, low, small, large, terminal)
            return sum(parts), (d, w, q), parts

        worst, where, parts = max(price(*cell) for cell in cells)
        return {
            "heavy": heavy,
            "maximizer": where,
            "parts": list(map(ceil, parts)),
            "ceiling": ceil(worst),
        }

    cases = [branch(False), branch(True)]
    ceiling = max(case["ceiling"] for case in cases)
    return {
        "cases": cases,
        "checks": checks,
        "ceiling": ceiling,
        "slack": pc.tc.BUDGET - ceiling,
    }


def verify():
    minimum, first = pc.primary(PRIMARY, ELL, D)
    A = 310807316
    assert minimum <= A
    first["minimum"] = minimum
    extra = (A - minimum) * (PRIMARY[0] - ELL + 1)
    first["margin"] += extra
    first["regular"] += extra + A - minimum
    del first["previous"]
    assert 0 < A - D < N // 4 and ELL**3 <= 54 * (ELL - 3) ** 2
    assert max(10 * K * LARGE[2], first["cutoff"] + 4) < pc.tc.BUDGET
    cells, small = pc.auxiliary(SMALL, A, D, CAPS)
    cells, large, large_caps = refine(A, cells)
    data = charge(A, cells, large_caps)
    assert data["slack"] >= 0, data
    return dict(
        agreements=A,
        first_failure_floor=N - A + 1,
        primary=first,
        small=small,
        large=large,
        large_caps=large_caps,
        cells=len(cells),
        **data,
    )


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled")
    print(json.dumps(verify(), sort_keys=True))
