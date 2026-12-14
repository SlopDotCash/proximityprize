"""Puncture averaging, a degree discount and greedy line certificates at half rate."""

if __name__ == "__main__":
    import sys as _sys
    if len(_sys.argv) > 1:
        _sys.exit("usage: shift_half.py")


from fractions import Fraction as Q
from math import ceil, comb
from types import SimpleNamespace
from unittest.mock import patch

if __package__:
    from . import stopped_half as h
else:
    import stopped_half as h

p = h.prior
N, D, B = h.n, h.D, h.B
A = 723236909
BANDS = (*h.BANDS[:2], (57, 457880000, Q(6, 5)))
HIGH = (5111935, 3748800, 6886422, 696949, 24068839)
TEN = (5120000, 3728800, 6897440, 695200, 24155200)


def common(t):
    """Charges outside the regular high-contact words of the fixed factor."""
    b = Q(h.k * N, t)
    K = 1 + 2 * b + 4 * b**2
    L = 4 * p.L3**3

    def phi(d, w, v, W):
        return p.pc.ci.second(4, d, w + 1, d, w, v, W)

    def three(d, w):
        return (p.pc.vol(3, d, w + 1) + phi(d, w, d, w)) * (L + K) + p.pc.vol(
            2, d, w
        ) * K

    _, W, v, _, _ = p.specs["light"]
    return (
        three(100, 55)
        + 56 * N**2
        + L * phi(100, 55, v, W)
        + p.pc.vol(4, 3317, 1843) * K
        + three(201, 111)
    )


def critical(degree, omitted):
    """Signed margin before and after puncturing, with explicit degree grading."""
    t = h.A
    m, W, v, c, C = HIGH
    tilt = ((3, 2, C),)
    z, P, U = h.dimensions(SimpleNamespace(W=W, v=v, c=c), tilt)
    rank = h.tc.rank(m, W, v, c, tilt)[2]
    initial = m * t * z - D * P + U - N * rank
    assert p.source(HIGH) == (z, rank, initial)
    mu, E, slope = BANDS[-1]
    gamma = t - degree + 4
    a, b = slope.as_integer_ratio()
    assert D - 1 <= degree <= D and 0 < slope * degree <= gamma + E and gamma < degree
    width = p.tot(
        HIGH, 0, 16, 8, 1, mu, a, b, b * (m * t + W + gamma - 1) // degree, False
    )
    margin = initial + (D - degree) * P - gamma * width
    print(
        "degree, signed full, omissions, signed punctured",
        degree,
        margin,
        omitted,
        margin + omitted * rank,
    )
    assert margin < 0 < margin + omitted * rank
    if degree == D:
        assert margin + (omitted - 1) * rank <= 0
        h.compare(HIGH, (16, 8, 1, mu), E, slope, missing=omitted)


def retained():
    h.duals()
    base = p.hh.specs["linear"]
    alt = p.specs["linear"]
    for sp in (HIGH, TEN, base):
        _, W, v, c, C = sp
        assert (
            0 < 4 * c <= W and C >= 3 * v and all(sp[i] <= alt[i] for i in (0, 1, 2, 4))
        )
    assert h.gamma - h.GAP > 4 and h.alpha**2 < h.MOMENT
    for mu, E, slope in BANDS[:2]:
        h.compare(alt, (16, 8, 1, mu), E, slope)
    cell = (16, 8, 1, 48)
    h.compare(base, cell, allowance=h.gamma - h.GAP)
    h.compare(base, cell, variance=h.MOMENT - h.alpha**2)
    h.compare(p.specs["light"], cell, allowance=4)
    H = p.lm.tail(alt[2], alt[1])
    assert (
        2 * p.lm.tail(base[2], base[1]) + 13 < H == 601901635468271523908032247173255026
    )
    return H


def degree_ten():
    """Only the large-excess test changes support. Keep the original marked test."""
    t, g = h.A, h.gamma
    E, l = 965000000, 2560
    h.compare(TEN, (10, 9, 1, 36), E, Q(15, 7))
    sp = p.specs["linear"]
    m, W, v, c, C = sp
    z, r, S = p.source(sp)
    assert 0 < E < 2 * D and 3 * g >= D and 10 * D - 9 > 7 * t
    early = p.tot(sp, l, 10, 9, 1, 48, 2, 1, m * t // D, True)
    rho = Q(h.tc.rank(m + 12 * l, W, v, c, ((3, 2, C),))[2] - r, 12 * l)
    assert 0 < rho <= z and 0 < early <= min(l * z, 2 * l * rho)
    save = 10 * D - 9 + g - 7 * t + E
    tail = g * p.tot(
        sp, l, 10, 9, 1, 36, 1, 3, 3 * (m * t + l * save + W + g - 1) // D, False
    )
    p.check("degree ten marked", S - tail + (save - g) * early - 2 * l * rho * E, m * z)


def replay(t):
    gamma = t - D + 4
    eta = p.gb.ci.fi.gamma(t, D) + 8
    print("agreements", t, flush=True)
    with (
        patch.multiple(
            h,
            A=t,
            gamma=gamma,
            eta=eta,
            alpha=Q(t, N),
            BANDS=BANDS,
            GAP=4200000,
            MOMENT=Q(453960, 10**6),
        ),
        patch.multiple(p, A=t, gamma=gamma, delta=t - D, eta=eta),
    ):
        critical(D, 3 if t == A else 7)
        if t == A - 1:
            critical(D - 1, 4)
        H = retained()
        ordinary = p.population(H)
        h.ordinary(Q(9, 26))
        degree_ten()
        p.hh.local()
        h.quadratic()
        h.stopped(
            "linear",
            (17, 8, 1, 51),
            55,
            204800,
            140000000,
            Q(3, 5),
            Q(1, 20000),
            126000000,
        )
        h.stopped(
            "adaptive",
            (15, 8, 2, 45),
            49,
            15360,
            140000000,
            Q(3, 5),
            Q(1, 20000),
            55000000,
        )
        h.stopped(
            "linear",
            (11, 9, 1, 33),
            44,
            179200,
            505000000,
            Q(9, 7),
            Q(13, 100000),
            85000000,
        )
    outside = common(t)

    def average(j, fixed=0):
        return ceil(outside + Q(H * comb(N - fixed, j), comb(N - t - fixed, j)))

    bound = average(3 if t == A else 4)
    print("outside, averaged, other branches", ceil(outside), bound, ordinary)
    assert bound < ordinary < B
    if t == A - 1:
        triple = average(4, 3)
        print("triple, seven", triple, average(7))
        assert average(7) > B and 3 * ordinary > 2 * (B + 1) + triple
        return ordinary


def verify():
    if not __debug__:
        raise RuntimeError("Enable assertions")
    replay(A)
    t = A - 1
    cap = replay(t)
    assert 0 < N - t < 2 * (t - D) and t > D + 1
    x = N - 2 * t + D + 1
    size = 2
    while x:
        x = x * cap // (B + 1)
        size += 1
    print("safe, adjacent, depth", N - A, N - t, size)
    assert size == 3376


if __name__ == "__main__":
    verify()
