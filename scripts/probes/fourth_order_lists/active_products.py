"""Verify active-products.md by exact support counts and the regular section budget."""

if __name__ == "__main__":
    import sys as _sys
    if len(_sys.argv) > 1:
        _sys.exit("usage: active_products.py")


from fractions import Fraction as F
from functools import cache
from math import ceil
from types import SimpleNamespace

if __package__:
    from . import eliminant_population as ep
else:
    import eliminant_population as ep

hl = ep.hl
D, A, N = ep.D, ep.A, ep.N
GAMMA = A - D + 4
M = 240000
L = M * A
# Each tuple is (weight, total degree, last degree, grade).
ROOT = (180048, 322758, 33030, 1131402)
Q = (175488, 322758, 26439, 1131303)
T = (180048, 321345, 32679, 1129083)
W = (176511, 322023, 33030, 1131402)
DEGREES = (56, 54, 53, 51, 49, 47, 45, 42, 40, 37, 33, 29, 24, 18, 10)


@cache
def surplus(spec):
    w, v, c, h = spec
    assert all(x <= y for x, y in zip(spec, ROOT))
    tilt = ((3, 2, h),)
    z, p, u = hl.dimensions(SimpleNamespace(W=w, v=v, c=c), tilt)
    rank = hl.rank(M, w, v, c, tilt)[2]
    assert rank == hl.rank(M, w, v, c, tilt, k=100003)[2]
    value = L * z - D * p + u - N * rank
    assert value > 0
    print("source", spec, "surplus", value, flush=True)
    return value


@cache
def layer(spec, d, w, q, slope=None, *, positive=0, multiplier=1):
    """Lower bound on the layer spacing using all shifts in a sixth coordinate."""
    weight, v, c, h = spec
    grade = max(3 * d, 5 * ((w + 3) // 4), 5 * positive)
    last = min(v // d, weight // w, c // q, h // grade)
    b, i, j, a, r, ell = (hl.LinearForm(e + (0,)) for e in hl.I)
    x = i + j + a + r
    t = b + x
    cuts = [
        t + d * ell - v,
        i + 2 * j + 3 * a + 4 * r + w * ell - weight,
        3 * t + 2 * x + grade * ell - h,
        r + q * ell - c,
    ]
    if slope:
        num, den = slope
        intercept = L + weight + multiplier * GAMMA
        cuts.append(den * t + num * ell - (intercept * den // D))
    box = [(0, v), (0, weight), (0, weight), (0, weight), (0, c), (1, last)]
    size = hl.count(box, cuts)
    assert size == hl.count(box, cuts, k=100003) > 0
    return F(surplus(spec), size)


def critical():
    assert (A, D, N, GAMMA) == (722000000, 536870911, 2**30, 185129093)
    assert tuple(surplus(spec) for spec in (Q, T, W)) == (
        137273729414900105120417819206328557,
        159675738197825170459481898532889800,
        148137523717940591390806672984348394,
    )
    for q, target in enumerate(
        (41430574, 82866066, 124306477, 165751808, 207202059), 1
    ):
        lower = layer(Q, q, 4 * q, q)
        assert ceil(lower) == target and lower > 41430573 * q
    assert layer(Q, 5, 20, 5) > GAMMA
    assert layer(W, 5, 19, 1) > GAMMA
    for w, d in enumerate(DEGREES, 4):
        assert layer(T if w <= 17 else W, d + 1, w, 1) > GAMMA
    assert ceil(layer(T, 1, 4, 1, (293, 5))) == 185141302 > GAMMA
    assert ceil(F(293 * D, 5)) - 4 - GAMMA - 1 == 31275506287
    print("critical degree caps", DEGREES, flush=True)


def active():
    # Leading last partial, first for the product and then each factor.
    assert 3 * (20 * (D - 4) + 16 * 41430573 + 16 + GAMMA) > 64 * D
    assert ceil(layer(Q, 4, 16, 4, (64, 3))) == 185534730 > GAMMA
    assert 3 * (5 * 41430573 - 16) > D
    for q, target in enumerate((46502161, 93010517, 139525071), 1):
        a = layer(Q, q, 4 * q, q, (16 * q, 3))
        assert 7 * (5 * a - 16 * q) > 3 * q * D
        b = layer(Q, q, 4 * q, q, (38 * q, 7))
        assert ceil(b) == target and b > 46500000 * q
        print("active last degree", q, "excess", ceil(b), flush=True)
    # Weight 18 with last degree 3, 2 or 1.
    assert 15 * (D - 4) + 18 + GAMMA > 15 * D
    assert ceil(layer(W, 5, 18, 3, (15, 1))) == 190791694 > GAMMA
    assert 2 * (10 * (D - 4) + 8 * 41430573 + 18 + GAMMA) > 21 * D
    lower = layer(W, 5, 18, 1)
    assert lower > 179000000 and 8 + 5 + 3 + 1 < 18
    for j, r in ((1, 9), (2, 6), (3, 4)):
        assert 2 * (F(5 * r * (D - 4) + j * lower, 5 - j) + 18 + GAMMA) > 21 * D
    assert 3 * 5 + 2 < 18
    assert ceil(layer(W, 6, 18, 1, (21, 2), positive=6)) == 185135626 > GAMMA


def simultaneous():
    for r, steps in ((2, ((21, 4), (23, 4))), (3, ((43, 8), (61, 10), (43, 7)))):
        bound = F(46500000, 3)
        for num, den in steps:
            assert (5 * (D - 4) + 4 + (4 * r + 1) * bound) * den >= num * D
            bound = layer(Q, 1, 4, 1, (num, den), multiplier=4 * r + 1)
        cases = (
            ((1, 1, 62881785), (1, 2, 95227027), (2, 1, 125763569))
            if r == 2
            else ((1, 2, 97501509),)
        )
        for q, other, target in cases:
            excess = q / (1 / bound - F(other, GAMMA))
            assert ceil(excess) == target
            print("factors", r, "last degrees", q, other, "excess", target, flush=True)


def population():
    assert ep.BUDGET == 154095187621958656428822154526901524485
    assert ep.E_CAPS == ((113031, 45073), (440000, 240000))
    assert L + 5 < ep.BUDGET
    small = ep.pc.vol(4, ep.X, ep.Y) * ep.K2
    outside = {}
    for w in (0, *range(4, 60)):
        value = small + ep.reduced(ep.Y - ep.ELL * w)[0]
        if w:
            value += ep.lead(129, w) + ep.phi(129, w, ep.X + 129, ep.Y + w) * (
                ep.GRAPH + ep.K2
            )
        outside[w] = value
    # An overflowing list requires a nonempty preliminary critical product.
    assert max(outside.values()) < ep.BUDGET
    for extra, total, largest in (
        (
            (0, 0),
            6400834021241597300262484532899480650,
            49231451200239019709519889998000681279,
        ),
        (
            ep.E_CAPS[0],
            7043087284827791580464887485671662666,
            49017366779043621616119089013743287274,
        ),
    ):
        caps = (ROOT[1] + 5 * 56 + extra[0], ROOT[0] + 5 * 18 + extra[1])
        assert all(x <= y for x, y in zip(caps, ep.E_CAPS[1]))
        # The first factor belongs to the preliminary product, even when
        # the new maximizing cofactor removes all its regular solutions.
        worst = max(
            (val + ep.phi(max(d, j + 1), j, *caps) * ep.GRAPH, w, j)
            for w, val in outside.items()
            for j, d in ep.DEGREES.items()
            if j == w or j <= w - 4
        )
        assert (ceil(worst[0]), *worst[1:]) == (total, 59, 20)
        assert 20 * total < ep.BUDGET and (ep.BUDGET + 1 - total + 2) // 3 == largest
        print("section caps", caps, "discarded", total, "one factor", largest)


def verify():
    if not __debug__:
        raise RuntimeError("Run with assertions enabled")
    critical()
    active()
    simultaneous()
    population()


if __name__ == "__main__":
    verify()
