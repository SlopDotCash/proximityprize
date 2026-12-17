"""Conditional arithmetic for four-observables.md. Run with assertions."""

if __name__ == "__main__":
    import sys as _sys
    if len(_sys.argv) > 1:
        _sys.exit("usage: four_observables.py")

from fractions import Fraction
from math import ceil

if __package__:
    from . import four_observables_symbols as symbols
    from .contact_deficit import ROWS, SUPPORT, D, K, N, R, separant_ladder, t
else:
    import four_observables_symbols as symbols
    from contact_deficit import ROWS, SUPPORT, D, K, N, R, separant_ladder, t


def margin(A, q, U, w, d, e):
    spec = SUPPORT[w]
    m, W, v, c, h = spec
    gap = A - D + 4 - U
    assert 3 * gap >= D and 0 < U < A - D and 16 * U + 100 < t.pr.B
    assert d > w >= 4 * q and 6 * A >= N and 10 * (A - K) >= N
    y, i, j, a, r, l = (t.pr.hl.LinearForm(b + (0,)) for b in t.pr.hl.I)
    x = i + j + a + r
    z = y + x
    bounds = [(0, v), (0, W), (0, W), (0, W), (0, c), (1, min(v // d, W // w, c // q))]
    cuts = [
        z + d * l - v,
        i + 2 * j + 3 * a + 4 * r + w * l - W,
        r + q * l - c,
        3 * z + 2 * x + (3 * d + e) * l - h,
        3 * z + (3 * d + 1) * l - (3 * (m * A + W + gap) // D),
    ]
    M = t.pr.hl.count(bounds, cuts)
    assert M == t.pr.hl.count(bounds, cuts, k=100003) > 0
    return (t.surplus(spec, A) - 1) // M - gap


def graph(q, w, d):
    return (
        separant_ladder.mixed(d - 1, w - 3, [(d, w)])
        if q == 1
        else separant_ladder.ladder(d, w, q)
    ) * (K + 4) ** 3


def verify():
    if not __debug__:
        raise RuntimeError("Enable assertions")
    symbols.verify()
    assert (N, D, K, R) == (
        2**30,
        2**29 - 1,
        2**29,
        146759943553630590310599705471681762236,
    )
    assert t.pr.B * 2**128 > 10**75
    assert [(w, d, 3 * d + e) for w, d, e in ROWS] == [
        (11, 24, 94),
        (11, 25, 93),
        (11, 26, 90),
        (11, 27, 81),
        (12, 22, 74),
        (12, 23, 69),
    ]
    for q, block, hits11, hits12, minimum, maximum in [
        (1, True, 722343000, 722352000, 24865, 146754890347676224907481639511329734656),
        (
            1,
            False,
            722346000,
            722355000,
            50647,
            146748525420020455690648811237465079808,
        ),
        (2, True, 722364000, 722370000, 35339, 146757216800237393990818482565024657408),
    ]:
        charges = []
        margins = []
        slope, offset = (Fraction(15, 2), 4) if block else (Fraction(8), 2)
        for w, d, e in ROWS:
            assert (q, w, d) in t.ref.rs.TERMINAL
            hits = hits11 if w == 11 else hits12
            _, W, v, _, _ = SUPPORT[w]
            cost = ceil(t.pr.ep.GRAPH * t.pr.ep.phi(d, w, v, W))
            price = graph(q, w, d)
            assert isinstance(price, (Fraction, int)) and price > 0
            U = int((Fraction(R - 1 - cost, price) - offset) / slope) // 1000 * 1000
            if block:
                b = 3 * U // 2
                assert 2 * b == 3 * U
                r, h, weight = 4 * b, 3 * U, 12 * b
            else:
                b = r = 4 * U
                h, weight = 2 * U, 2 * r
            level = r * (r + b - 2) // 2 + weight
            assert level == (r - h) * (slope * U + offset)
            size = r + b - 1
            assert size < 10**8 and 32 * U + 200 < t.pr.B
            assert size * 30 * (size + 4) < 10**22
            assert size * (30 * (size + 4) + size * 10**22) < 10**40
            charge = cost + ceil(Fraction(price * level, r - h))
            delta = margin(hits, q, U, w, d, e)
            assert charge < R and delta > 0
            print(
                q,
                "block" if block else "scalar",
                hits,
                w,
                d,
                U,
                delta,
                charge,
                flush=True,
            )
            charges.append(charge)
            margins.append(delta)
        assert min(margins) == minimum and max(charges) == maximum


if __name__ == "__main__":
    verify()
