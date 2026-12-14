"""Check the minimal-weight deletions in squarefree-layers-half.md."""

if __name__ == "__main__":
    import sys as _sys
    if len(_sys.argv) > 1:
        _sys.exit("usage: squarefree_layers_half.py")


import itertools
from fractions import Fraction as F
from math import ceil
from types import SimpleNamespace

if __package__:
    from . import active_products as ap
else:
    import active_products as ap

N, A, D, ep, hl = ap.N, ap.A, ap.D, ap.ep, ap.hl
ALPHA = F(A, N)
CAP = F(62, 10000)
FULL = (20000, 14624, 26896, 2203, 94275)
TAIL = (10000, 5950, 13470, 0, 0)


def local():
    """Optimize both branches on the full real marking interval."""
    slopes = {0: 0, 2: 6720, 3: 6900, 4: 9700, 5: 8965, 6: 8646, 7: 8910}
    peak, tests = (F(-100),), 0
    for u in (0, *range(2, 57)):
        s = F(slopes.get(u, 9400), 10000)
        assert 0 <= s <= 1
        h, k = F(3 * (u + 1), 4), max(F(8), F(3 * u, 5))
        for b in range(u + 1):
            for y in range(min(b, u - b) + 1):
                cost = F(b * (b - 1) + y * y, 2 * (u - 1)) if u else F(0)
                for lo, hi, slope, offset in (
                    (F(0), F(4, 5), F(y - 1, 4), 0),
                    (F(4, 5), F(1), 1 - y, y - 1),
                ):
                    p = min(hi, max(lo, ALPHA + (b + 1 + slope - h) / (2 * k)))
                    beta = min(p / 4, 1 - p)
                    assert beta * (y - 1) == slope * p + offset
                    value = (
                        p * (b + 1)
                        + beta * (y - 1)
                        - s * (cost - F(u, 4))
                        - F(u, 2)
                        - h * (p - ALPHA)
                        - k * (p - ALPHA) ** 2
                        + (k - 8) * CAP
                    )
                    peak = max(peak, (value, u, b, y, p))
                    tests += 1
    assert tests == 33346 and peak[0] + F(56, N) < F(537, 1000)
    assert peak[:4] == (F(14075759673, 26214400000), 6, 4, 1)
    print("local checks, maximum and state", tests, peak)


def counts(spec):
    m, w, v, c, grade = spec
    tilt = ((3, 2, grade),) if grade else ()
    assert 4 * c <= w <= v and (not grade or grade >= max(3 * v, 5 * w))
    z, total, weight = hl.dimensions(SimpleNamespace(W=w, v=v, c=c), tilt)
    _, i, j, a, r, _ = (hl.LinearForm(e + (0,)) for e in hl.I)
    tuples = hl.count(
        [(0, 0), (0, w), (0, w), (0, w), (0, c), (0, 0)],
        [i + 2 * j + 3 * a + 4 * r - w],
    )
    rank = hl.rank(m, w, v, c, tilt)[2]
    assert rank == hl.rank(m, w, v, c, tilt, k=100003)[2]
    expected = {
        FULL: (
            1582863431775605161,
            25724065124159289155884,
            18159686505017737836638,
            8382522134348271950154,
            77540463331761,
        ),
        TAIL: (
            62975692107264,
            507309354616255016,
            276244281572132112,
            171787888402806734,
            5861577712,
        ),
    }
    assert (z, total, weight, rank, tuples) == expected[spec]
    print("support, moments, rank, tuples", spec, z, total, weight, rank, tuples)
    return z, total, weight, rank, tuples


def margin(spec, data, scale, x, loss=0, *, length=1, constant=5):
    m = spec[0]
    z, total, weight, rank, tuples = data
    target = min(CAP, (F(x - constant, length * N) - F(37, 1000)) / 8)
    assert 0 < target <= CAP < F(2, 25) ** 2 and scale * A < m * N
    if spec == TAIL:
        assert target == CAP
    cutoff = (m - 1) * A + int(N * scale * target)
    quadratic, linear = (F(9, 14), 3) if spec[-1] else (F(1, 2), 1)
    debit = tuples * N * (quadratic * scale**2 * target + linear * scale * F(2, 25))
    surplus = cutoff * z - D * total + weight - N * rank - debit - loss
    assert surplus > 0
    return surplus // (m * z)


def comparisons():
    data = counts(FULL)

    def bands(points, mass):
        return [
            margin(FULL, data, 15877, x, y * mass)
            for x, y in itertools.pairwise(points)
        ]

    coarse = ep.mass(FULL, 1, 5, 4, 1)[2]
    assert coarse == 996845075126586052351
    assert bands([46500000, 54000000, 66000000, 85000000, 94000000], coarse) == [
        22979,
        17234,
        14340,
        673643,
    ]
    assert ap.GAMMA == A - D + 4 and ap.GAMMA < 2 * 94000000
    for q, d in enumerate((6, 12, 16), 1):
        mass = q * ep.mass(FULL, 1, d, 4 * q, q)[2]
        assert mass <= coarse
        points = (
            [46500000, 56000000, 71000000, 94000000]
            if q < 3
            else [46500000, 54000000, 66000000]
        )
        assert q == 1 or q * points[-1] >= ap.GAMMA
        floors = bands(points, mass)
        assert (mass, floors) == {
            1: (967613604556296534499, [11710, 24582, 65818]),
            2: (966822676388414816576, [13109, 26356, 68167]),
            3: (985519759299149911383, [42297, 40845]),
        }[q]
        print(
            "last degree, scaled mass, endpoints, floors",
            q,
            mass,
            points,
            floors,
        )
    tail = margin(TAIL, counts(TAIL), 10744, 94000000)
    assert tail == 111583
    print("tail floor", tail)

    # The adjacent cubic uses absolute excess and a length-four coefficient.
    assert ap.DEGREES[13 - 4] == 37
    assert ceil(ap.layer(ap.W, 37, 13, 3)) == 185645538 > ap.GAMMA
    first = ceil(ap.layer(ap.W, 28, 13, 3))
    assert first == 166858038
    mass = ep.mass(FULL, 1, 28, 13, 3)[2]
    assert mass == 276841938646698651434
    points = [first, 169900000, 174200000, 180300000, ap.GAMMA]
    floors = [
        margin(FULL, data, 15877, x, y * mass, length=4, constant=4 + 13)
        for x, y in itertools.pairwise(points)
    ]
    assert floors == [160, 289, 281, 33715]
    print("adjacent cubic, mass, endpoints, floors", mass, points, floors)


def population():
    aux = 3 * FULL[2] + TAIL[2], 3 * FULL[1] + TAIL[1]
    assert aux == (94158, 49822)
    assert aux[0] <= 129200 and aux[1] <= 70700
    charges = []
    for w in (4, 8, 12):
        d = ap.DEGREES[w - 4]
        charge = ceil(ep.GRAPH * ep.phi(max(d, w + 1), w, *aux))
        charges.append(charge)
        print("caps, degree, weight, charge", aux, d, w, charge)
    assert charges == [
        20304713350238266381413247715502460,
        111231167334678202835073800623104000,
        279378217040307599455960451615050411,
    ]
    adjacent = 4 * FULL[2] + 56, 4 * FULL[1]
    assert adjacent == (107640, 58496)
    assert adjacent[0] <= 129200 and adjacent[1] <= 70700
    charge = ceil(ep.GRAPH * ep.phi(36, 13, *adjacent))
    assert charge == 367395638999493255264295561281395219
    common = max(
        ceil(ep.GRAPH * ep.phi(max(d, w + 1), w, 129200, 70700))
        for w, d in ep.DEGREES.items()
    )
    assert common == 854248302679247313960229538420326400
    # Prior ceiling from mixed_contact_defect.population().
    remaining = ep.BUDGET + 1 - 6480995765648818804262219516799435850 - common
    assert remaining == 146759943553630590310599705471681762236
    print("adjacent, common, remaining", charge, common, remaining)


def verify():
    if not __debug__:
        raise RuntimeError("Enable assertions")
    assert (N, A, D) == (2**30, 722000000, 2**29 - 1)
    local()
    comparisons()
    population()


if __name__ == "__main__":
    verify()
