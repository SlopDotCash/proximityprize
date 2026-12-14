"""Top length q+1 at weight 4q+1 for q=2,3. See adjacent-layers.md."""

if __name__ == "__main__":
    import sys as _sys
    if len(_sys.argv) > 1:
        _sys.exit("usage: adjacent_layers.py")


from fractions import Fraction as F
from functools import cache
from math import ceil, isqrt

if __package__:
    from . import squarefree_layers_half as sq
else:
    import squarefree_layers_half as sq

ap, ep = sq.ap, sq.ep
N, A, D, GAMMA = ap.N, ap.A, ap.D, ap.GAMMA
ALPHA, CAP = F(A, N), F(62, 10000)
SUPPORT, SCALE = sq.FULL, 15877
CURVATURES = (8, 10, 12, 16, 24)
# Degree range, number of intervals, smallest floor after division by Z.
ROWS = {
    2: (
        (11, 14, 4, 5),
        (15, 16, 5, 33),
        (17, 17, 6, 112),
        (18, 18, 10, 20),
        (19, 19, 11, 18),
        (20, 20, 13, 11),
        (21, 21, 18, 5),
        (22, 22, 10, 11),
        (23, 23, 7, 41),
        (24, 25, 5, 43),
        (26, 47, 4, 25),
    ),
    3: ((15, 20, 2, 158), (21, 23, 2, 7), (24, 27, 3, 54), (28, 36, 2, 78)),
}


def parameters(u, k):
    """Discriminant multiplier and linear coefficient of the site deviation."""
    if u == 0:
        return F(0), F(1)
    if u == 2:
        return ALPHA, F(5, 2)
    h = F(3 * (u + 1), 4)
    if u <= 7:
        b = (2, 2, 3, 4, 5)[u - 3]
        return min(F(1), F(u - 1, b) * (ALPHA + (2 * b + 3 - 2 * h) / (4 * k))), h
    return F(94, 100), h


@cache
def layer_price(u, curvature):
    """Price one squarefree layer by maximizing the local quadratics over real p."""
    k = max(F(curvature), F(3 * u, 5))
    slope, center = parameters(u, k)
    assert 0 <= slope <= 1 and (u == 0 or 2 <= u <= 56)
    best = None
    for b in range(u + 1):
        for y in range(min(b, u - b) + 1):
            cost = F(b * (b - 1) + y * y, 2 * (u - 1)) if u else F(0)
            # beta=min(9/50,p,1-p). Use just beta<=9/50 for y>=1.
            lines = [(0, F(9, 50))]
            if y == 0:
                lines.extend([(1, 0), (-1, 1)])
            for i, j in lines:
                t = b + 1 + i * (y - 1)
                value = (
                    ALPHA * t
                    + j * (y - 1)
                    - slope * (cost - F(u, 4))
                    - F(u + 1, 2)
                    + (t - center) ** 2 / (4 * k)
                )
                if best is None or value > best:
                    best = value
    return best + (k - curvature) * CAP


@cache
def price(curvature, r, budget):
    """Relax the nesting but keep the sum of the layer degrees bounded."""
    if r == 0:
        return F(0)
    return max(
        layer_price(u, curvature) + price(curvature, r - 1, budget - u)
        for u in (0, *range(2, budget + 1))
    )


def intervals(q, lo, hi, data):
    """Cover all integer excesses, charging absolute excess at each upper endpoint."""
    w, r = 4 * q + 1, q + 1
    m = SUPPORT[0]
    jets, degree, weight, rank, tuples = data
    mass = ep.mass(SUPPORT, 1, lo, w, q)[2]
    left = ceil(ap.layer(ap.W, lo, w, q))
    assert 0 < left <= GAMMA and mass > 0
    print("last degree, degrees, first excess, mass", q, lo, hi, left, mass)
    while left <= GAMMA:
        variance, chosen = max(
            ((F(left - hi - w, N) - price(k, r, hi - r)) / (k * r), k)
            for k in CURVATURES
        )
        assert 0 < variance < CAP
        upper = F(1 + isqrt(int(variance * 10**12)), 10**6)
        assert upper**2 > variance
        cutoff = (m - 1) * A + int(N * SCALE * variance)
        debit = tuples * N * (F(9, 14) * SCALE**2 * variance + 3 * SCALE * upper)
        surplus = cutoff * jets - D * degree + weight - N * rank - debit
        right = min(GAMMA, ceil(surplus / mass) - 1)
        assert left <= right and surplus > right * mass
        yield right, chosen, (surplus - right * mass) // jets
        left = right + 1


def replay():
    """Return the independent maximum proper-section charge for each last degree."""
    if not __debug__:
        raise RuntimeError("Enable assertions for the checks")
    assert (N, D, A, GAMMA) == (2**30, 2**29 - 1, 722000000, A - D + 4)
    assert SUPPORT == (20000, 14624, 26896, 2203, 94275)
    assert SCALE * A < SUPPORT[0] * N
    data = sq.counts(SUPPORT)
    assert ap.DEGREES[9 - 4] == 47 and ap.DEGREES[13 - 4] == 37
    assert ceil(ap.layer(ap.W, 37, 13, 3)) == 185645538 > GAMMA
    maximum = {}
    for q, rows in ROWS.items():
        w = 4 * q + 1
        covered = [d for lo, hi, _, _ in rows for d in range(lo, hi + 1)]
        assert covered == list(range(11, 48) if q == 2 else range(15, 37))
        charges = []
        for lo, hi, count, floor in rows:
            cuts = list(intervals(q, lo, hi, data))
            assert cuts[-1][0] == GAMMA and len(cuts) == count
            assert min(item[2] for item in cuts) == floor > 0
            v, weight = count * SUPPORT[2] + 56, count * SUPPORT[1]
            assert w + 1 <= hi and weight <= v < D + 1 - 2600
            charge = ceil(ep.GRAPH * ep.phi(hi, w, v, weight))
            charges.append(charge)
            print("right endpoints, curvatures, floors", cuts)
            print("section degree, weight, charge", v, weight, charge)
        maximum[q] = max(charges)
    assert maximum == {
        2: 341726320556025446173841759358156800,
        3: 205032573688074279463436194799943680,
    }
    print("maximum charge by last degree", maximum)
    return maximum


if __name__ == "__main__":
    replay()
