"""Exact production tests for separate-degrees.md. Python 3, assertions enabled."""

if __name__ == "__main__":
    import sys as _sys
    if len(_sys.argv) > 1:
        _sys.exit("usage: separate_degrees.py")


from fractions import Fraction
from math import ceil, prod

if __package__:
    from .local_band_four import Slab, tq
else:
    from local_band_four import Slab, tq

N = tq.N

# A, primary multiplicity, improved rank, limits for q=1 starting at w=4
# and for q>=2 starting at w=8. The latter use degree pairs unless
# a step is given for the affine chart.
PROFILES = (
    (724705370, 39, 30012308740359890520, (19, 16, 12, 6), ()),
    (476530125, 44, 81533578597531764936, (23, 21, 18, 14, 9, 2), ((4, 5),)),
    (313905045, 60, 142648691290829949421, (31, 29, 26, 23, 19, 14, 7), ((7, None),)),
    (
        207880380,
        55,
        251495808217397092255,
        (39, 36, 33, 30, 26, 20, 13, 4),
        ((16, None), (9, None)),
    ),
)


def linear(A, k, d, w):
    assert d >= 1 and w >= 4 and k * (d + 1) < tq.base.BLS
    D, W = max(1, d - 1), w - 3
    first = Fraction(4 * D * W**3, 6)
    if w < 7:
        return first
    second = Fraction(A * (d * W**4 + 4 * w * D * W**3), 24 * N)
    return max(first, second)


def general(d, w, b):
    assert d >= 2 and w >= 8
    if b is None:
        D, W = d - 1, w - 3
        return Fraction(d * (2 * w + 1) * W**4 + 4 * w * (w + 1) * D * W**3, 120)
    assert b >= 0 and 10 + 5 * b < tq.base.BLS
    j = 10 * d + w * b
    e = max(10, j - 10 - 3 * b)
    return Fraction(j * (j + b) * e**4, prod(10 + i * b for i in range(6)))


def check(profile, old, primary):
    A, l, rank, one, many = profile
    prev, _, W, v, c, _, Z, moment, _, _ = old
    den, m4, W4, v4, _, b, _, L4, r4, s4 = primary
    k = N // den
    D = k - 1
    assert N % den == 0 and 6 <= k < A < prev < N
    assert 4 <= l <= m4 and l**3 <= 108 * (l - 3) ** 2
    assert b >= 10 and 2 * v4 // l >= 2 and 10 * (v4 // l) + b * (W4 // l) >= 10 + 4 * b
    assert max(l * (10 * v4 + b * W4), 2 * W + v + 1, N) < tq.base.BLS
    rows = list(tq.base.fourth.layers(m4, W4, v4))
    assert sum(t[1] for t in rows) == r4
    assert sum(z * (L4 - D * t) for t, (z, _) in enumerate(rows)) == s4 > N * r4 + L4
    assert D * v4 < L4 and L4 + (l - 1) * (A - D) <= m4 * A
    board = Slab(8000, W, v, c).make()
    assert (board.r, board.z, board.moment) == (rank, Z, moment)
    cuts = [(d + 1, w, 1) for w, d in enumerate(one, 4)] + [(1, 4 + len(one), 1)]
    cuts += [(d + 1, w, 2) for w, (d, _) in enumerate(many, 8)] + [
        (2, 8 + len(many), 2)
    ]
    charges = [linear(A, k, d, w) for w, d in enumerate(one, 4)]
    charges += [general(d, w, step) for w, (d, step) in enumerate(many, 8)]
    cost = ceil(max(charges))
    loss, worst = max((board.loss(A, D, *cut), cut) for cut in cuts)
    surplus = 8000 * A * Z - D * moment - N * rank - (A - D) * loss
    assert surplus > 0
    off = tq.base.charge(den, A, W4, v4, l, b, W, v)
    total = off + cost * Fraction(k * N, A) ** 4
    assert total < tq.base.BLS
    after = A - 1
    blocked = L4 + (l - 1) * (after - D) > m4 * after or (
        8000 * after * Z - D * moment - N * rank
        <= (after - D) * board.loss(after, D, *worst)
    )
    assert blocked
    print(
        f"1/{den} safe {N - A} gain {prev - A} loss {loss} at {worst} surplus {surplus} "
        f"cost {cost} charge {ceil(total)} next contact or cut fails {blocked}",
        flush=True,
    )


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled.")
    assert len(PROFILES) == len(tq.PROFILES) == len(tq.base.fourth.PROFILES) == 4
    for args in zip(PROFILES, tq.PROFILES, tq.base.fourth.PROFILES):
        check(*args)
