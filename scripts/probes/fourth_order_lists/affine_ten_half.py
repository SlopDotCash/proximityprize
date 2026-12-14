"""Affine tail certificate for the degree-ten comparison in affine-ten-half.md."""

if __name__ == "__main__":
    import sys as _sys
    if len(_sys.argv) > 1:
        _sys.exit("usage: affine_ten_half.py")


from fractions import Fraction as Q
from itertools import product
from types import SimpleNamespace

if __package__:
    from . import stopped_half as h
else:
    import stopped_half as h

D, N, tc, prior = h.D, h.n, h.tc, h.prior
SUPPORT = (5120000, 3732795, 6897106, 697711, 24188730)
STEPS = 1009


def top_weight():
    """The three low H-rows detect every possible pure top V-weight column."""
    for weight in (8, 9):
        cols = [
            (1, j + a + b, a + b)
            for i, j, a, b in product(range(4), range(4), range(4), range(2))
            if i + j + a + b <= 3 and i + 2 * j + 3 * a + 4 * b == weight
        ]
        if weight == 8:
            (_, x, y), (_, u, t), (_, w, s) = cols
            assert abs((u - x) * (s - y) - (t - y) * (w - x)) == 1
        else:
            assert len(cols) == 2 and abs(cols[0][2] - cols[1][2]) == 1


def projected(sp, steps, cutoff, grade, direction=100003):
    """Positive tuples admitting a tail correction, counted with weights 1 and s-steps."""
    _, W, v, c, C = sp
    i, j, a, r, s, aux = (tc.LinearForm(e + (0,)) for e in tc.I)
    stop = min(v // 10, W // 9, c, C // grade)
    box = [(0, W)] * 3 + [(0, c), (steps + 1, stop), (1, stop)]
    x = i + j + a + r
    cuts = [
        i + 2 * j + 3 * a + 4 * r + 9 * s - W,
        r + s - c,
        x + 10 * s - v,
        2 * x + 3 * (cutoff - 13 * s + 1) + grade * s - C,
    ]
    return tuple(
        tc.count(box, cuts + [aux - bound], k=direction) for bound in (1, s - steps)
    )


def small_checks():
    """Compare the projection and affine tail estimate with direct enumeration."""
    sp = 0, 41, 48, 5, 176
    _, W, v, c, C = sp
    for grade, cutoff in product((36, 37), (49, 51, 54)):
        count = moment = 0
        extra = [0] * 18
        for s in range(2, 5):
            u = W - 9 * s
            for i, j, a, r in product(
                range(u + 1), range(u // 2 + 1), range(u // 3 + 1), range(c - s + 1)
            ):
                if i + 2 * j + 3 * a + 4 * r > u:
                    continue
                x = i + j + a + r
                if (
                    x + 10 * s <= v
                    and 2 * x + 3 * (cutoff - 13 * s + 1) + grade * s <= C
                ):
                    count += 1
                    moment += s - 1
                for t in range(max(x, cutoff - 13 * s + 1), v - 10 * s + 1):
                    if 3 * t + 2 * x + grade * s <= C:
                        for shift in range(len(extra)):
                            extra[shift] += (
                                7 * (t - cutoff + 13 * s) <= 4 + (s - 1) * shift
                            )
        assert projected(sp, 1, cutoff, grade) == (count, moment)
        assert all(
            7 * v0 <= 4 * count + shift * moment for shift, v0 in enumerate(extra)
        )


def degree_ten(t):
    """Check the ordinary and both marked cases at t agreements."""
    if not __debug__:
        raise RuntimeError("Enable assertions for verification")
    m, W, v, c, C = SUPPORT
    l = STEPS
    gamma = t - D + 4
    E = 3 * D - gamma
    base = 10 * D - 9 + gamma - 7 * t
    assert (D, N) == (2**29 - 1, 2**30)
    assert 0 < gamma < D and base > gamma and 0 < E < 3 * D
    assert 0 < 4 * c <= W <= h.specs["linear"][1] and 0 < v <= h.specs["linear"][2]
    assert C >= 3 * v and max(v, W) < h.k - 2600
    assert (
        max(m + 12 * l, v + 2 * W + 1, C, v * D, m * t + l * (base + E) + W + gamma)
        < h.B
    )
    top_weight()
    tilt = ((3, 2, C),)
    z, P, U = h.dimensions(SimpleNamespace(v=v, W=W, c=c), tilt)

    def rank(order):
        return tc.rank(order, W, v, c, tilt)[2]

    r = rank(m)
    surplus = m * t * z - D * P + U - N * r
    assert prior.source(SUPPORT) == (z, r, surplus + m * (prior.A - t) * z)

    def secant(b):
        return Q(rank(m + b * l) - r, b * l)

    short, long = secant(4), secant(12)
    assert 0 < short <= long <= z and 7 * long <= 8 * short
    ordinary = prior.tot(
        SUPPORT, 0, 10, 9, 1, 36, 3, 1, (m * t + W + gamma - 1) // D, False
    )
    prior.check(("ordinary", t), surplus - gamma * ordinary, m * z)
    cutoff, rem = divmod(m * t + l * (base + E) + W + gamma - 1, D)
    for low, high, rho in ((36, 36, short), (37, 48, long)):
        early = prior.tot(SUPPORT, l, 10, 9, 1, high, 0, 1, (m * t - E) // D, True)
        tail = prior.tot(SUPPORT, l, 10, 9, 1, low, 3, 1, cutoff, False)
        n0, n1 = projected(SUPPORT, l, cutoff, low)
        assert (n0, n1) == projected(SUPPORT, l, cutoff, low, 100019)
        assert 0 < early <= l * z and 0 < n0 <= n1
        for e in (0, E):
            cost = gamma * (tail + Q(rem * n0 + (E - e) * n1, D))
            margin = surplus + (base + e - gamma) * early - 2 * l * rho * e - cost
            prior.check(("marked", t, low, high, e), margin, m * z)


if __name__ == "__main__":
    small_checks()
    for agreements in (723210000, 723206598):
        degree_ten(agreements)
