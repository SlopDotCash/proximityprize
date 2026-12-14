"""Exact checks for mixed-cubic-layers.md at 722 million agreements."""

if __name__ == "__main__":
    import sys as _sys
    if len(_sys.argv) > 1:
        _sys.exit("usage: mixed_cubic_layers.py")


from fractions import Fraction as F
from functools import cache
from itertools import combinations_with_replacement, pairwise, product
from math import ceil

if __package__:
    from . import adjacent_defect as defect
    from . import adjacent_layers as adjacent
else:
    import adjacent_defect as defect
    import adjacent_layers as adjacent

sq, lm = defect.sq, defect.lm
ap, ep = sq.ap, sq.ep
N, A, D = sq.N, sq.A, sq.D
DEGREES = (0, *range(2, 32))
SLOPES = {
    0: 0,
    2: 6720,
    3: 6900,
    4: 9700,
    5: 8965,
    6: 8646,
    7: 8910,
    8: 9200,
    9: 9100,
    10: 9500,
}


def local():
    """Check the defective-site identity and the ordinary-order equality case."""
    defect.local(3)
    terms = [
        e
        for e in product(range(14), range(7), range(5), range(4))
        if lm.weight(e) <= 13
    ]
    cols = [lm.expand(e) for e in terms if lm.weight(e) == 13]
    basis = {}
    for e in terms:
        if lm.weight(e) < 9 or (lm.weight(e) == 13 and sum(e) < 5):
            lm.independent(basis, [col[e] for col in cols])
    assert len(basis) == len(cols) == 39


def curvature(u):
    return max(F(8), F(3 * u, 5))


@cache
def peak(u, y, bonus=0, content=None):
    """Maximize the layer expression, optionally including one fifth of the correction."""
    assert 0 <= bonus <= y <= u // 2
    s = F(SLOPES.get(u, 9400), 10000)
    assert 0 <= s <= 1
    h = F(3 * (u + 1), 4)
    k = curvature(u)
    best = None
    for b in range(y, u - y + 1):
        cost = F(b * (b - 1) + y * y + bonus, 2 * (u - 1)) if u else F(0)
        r, t = F(b + 1), F(y - 1)
        base = -s * (cost - F(u, 4)) - F(u + 1, 2)
        if content is not None:
            r += F(content, 5)
            t += F(1 + content, 5)
            base -= F(content, 5)
        for lo, hi, slope in [(F(0), F(4, 5), r + t / 4), (F(4, 5), F(1), r - t)]:
            p = min(hi, max(lo, sq.ALPHA + (slope - h) / (2 * k)))
            beta = min(p / 4, 1 - p)
            value = (
                base + p * r + beta * t - h * (p - sq.ALPHA) - k * (p - sq.ALPHA) ** 2
            )
            if best is None or value > best:
                best = value
    assert best is not None
    return best


def profiles():
    """Nested exceptional differences sum to four including the content."""
    for v in range(4):
        jumps = 1 + int(v == 0)
        for asc in combinations_with_replacement(range(5), 5):
            if sum(asc) + v == 4 and asc[-1] >= jumps:
                y = asc[::-1]
                bonus = y if y[0] == jumps else (jumps, 0, 0, 0, 0)
                yield v, y, bonus


def bounds():
    good = {u: max(peak(u, y) for y in range(u // 2 + 1)) for u in DEGREES}
    states = list(profiles())
    assert len(states) == 10
    data = []
    c0 = F(111, 1000)
    for asc in combinations_with_replacement(DEGREES, 5):
        if sum(asc) > 31:
            continue
        u = asc[::-1]
        ordinary = sum(good[x] for x in u)
        exceptional = max(
            (
                sum(peak(x, i, e, v) for x, i, e in zip(u, y, bonus, strict=True))
                for v, y, bonus in states
                if all(2 * i <= x for x, i in zip(u, y, strict=True))
            ),
            default=None,
        )
        if exceptional is None:
            t = F(1, 2)
        else:
            gap = max(F(0), ordinary - exceptional)
            t = min(F(1, 2), gap / (gap + F(1, 5)))
        assert 0 <= t <= F(1, 2) and 2 * (1 - t) >= t
        c = (1 - t) * ordinary + t * c0
        if exceptional is not None:
            c = max(c, (1 - t) * exceptional + t * (c0 + F(1, 5)))
        slope = (1 - t) * sum(map(curvature, u)) + 24 * t
        data.append((sum(u), c, slope, u))
    assert len(data) == 3350
    data.append((0, c0, 24, ()))  # B identically zero.
    return data


def compare(d, data, counts):
    """Use absolute excess and the same fixed markings throughout each interval."""
    m, scale = sq.FULL[0], 15877
    z, degree, weight, rank, tuples = counts
    assert scale * A < m * N and sq.CAP < F(2, 25) ** 2
    start = ceil(ap.layer(ap.W, d, 13, 3))
    mass = ep.mass(sq.FULL, 1, d, 13, 3)[2]
    assert start <= ap.GAMMA and mass > 0
    endpoints = [start, ap.GAMMA]
    if d <= 32:
        endpoints.insert(1, (start + ap.GAMMA) // 2)
    margins = []
    for x, y in pairwise(endpoints):
        variance, u = min(
            ((F(x - 60, N) - c) / k, u) for total, c, k, u in data if total <= d - 5
        )
        assert 0 < variance < sq.CAP
        cut = (m - 1) * A + int(N * scale * variance)
        debit = tuples * N * (F(9, 14) * scale**2 * variance + F(6, 25) * scale)
        raw = cut * z - D * degree + weight - N * rank - debit - y * mass
        assert raw > 0
        margins.append((raw // (m * z), u))
    print(
        "degree, excess endpoints, mass, margins and minimizing tuples",
        d,
        endpoints,
        mass,
        margins,
        flush=True,
    )
    caps = len(margins) * sq.FULL[2] + d - 5, len(margins) * sq.FULL[1]
    assert caps[0] <= 129200 and caps[1] <= 70700
    return min(margins)[0], ceil(ep.GRAPH * ep.phi(d, 13, *caps))


def verify():
    if not __debug__:
        raise RuntimeError("Enable assertions")
    assert (N, A, D, ap.GAMMA) == (2**30, 722000000, 2**29 - 1, A - D + 4)
    assert ap.DEGREES[13 - 4] == 37 and ceil(ap.layer(ap.W, 37, 13, 3)) > ap.GAMMA
    local()
    sq.local()
    counts = sq.counts(sq.FULL)
    data = bounds()
    for lo, hi in [(15, 32), (33, 36)]:
        results = {d: compare(d, data, counts) for d in range(lo, hi + 1)}
        minimum = min((floor, d) for d, (floor, _) in results.items())
        charge = max(val for _, val in results.values())
        assert (minimum, charge) == {
            15: ((9297, 31), 162801578852633145555176267599663256),
            33: ((671, 33), 91859336373289704056355183327002018),
        }[lo]
        print("degree range, minimum and charge", lo, hi, minimum, charge, flush=True)
    # The length-four branch uses the existing adjacent-layer calculation.
    assert adjacent.SUPPORT == sq.FULL and adjacent.SCALE == 15877
    charges = []
    covered = []
    for lo, hi, count, floor in adjacent.ROWS[3]:
        cuts = list(adjacent.intervals(3, lo, hi, counts))
        assert len(cuts) == count and min(cut[2] for cut in cuts) == floor > 0
        assert cuts[-1][0] == ap.GAMMA
        covered.extend(range(lo, hi + 1))
        v, w = count * sq.FULL[2] + 56, count * sq.FULL[1]
        assert v <= 129200 and w <= 70700
        charges.append(ceil(ep.GRAPH * ep.phi(hi, 13, v, w)))
    assert covered == list(range(15, 37))
    assert max(charges) == 205032573688074279463436194799943680
    print("length four maximum", max(charges))


if __name__ == "__main__":
    verify()
