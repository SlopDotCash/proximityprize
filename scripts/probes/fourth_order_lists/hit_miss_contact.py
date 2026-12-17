"""Exact quotient losses and hit frequencies. See hit-miss-contact.md."""

if __name__ == "__main__":
    import sys as _sys
    if len(_sys.argv) > 1:
        _sys.exit("usage: hit_miss_contact.py")


from fractions import Fraction
from math import ceil
from itertools import product

if __package__:
    from . import separate_degrees as sd
else:
    import separate_degrees as sd

tq, N = sd.tq, sd.N
# A, primary multiplicity, residual total degree caps for weights starting
# at 4 (q=1) or 8 (q>=2). The last entry marks the hit/miss improvement.
PROFILES = (
    (724637901, 38, (81, 56, 17, 6, 3), (3,), False),
    (476419493, 43, (95, 95, 47, 20, 10, 5, 3), (4, 3), True),
    (313823015, 59, (111, 111, 111, 64, 33, 19, 12, 8, 6, 4), (7, 4), True),
    (
        207879818,
        55,
        (158, 158, 158, 158, 87, 51, 32, 22, 15, 11, 9, 7, 5),
        (19, 9, 5),
        False,
    ),
)


def loss(board, A, D, d, w, q, gap, *, shift=0, degree_excess=0):
    """Number of X coefficients in the difference of the two cutoffs.

    degree_excess is a certified lower bound on Delta - (D*d-w).
    """
    assert degree_excess >= 0
    total = 0
    for i in range(1, min(board.v // d, board.W // w, board.c // q) + 1):
        v, W, c = board.v - i * d, board.W - i * w, board.c - i * q
        L = board.m * A + shift - i * (D * d + degree_excess + gap)
        if L + gap <= 0:
            break
        hi = min(v, (L + gap - 1) // D)
        lo = min(v, max(-1, L // D))
        full = board.count(lo, W, c) if lo >= 0 else 0
        total += gap * full
        for j in range(lo + 1, hi + 1):
            more = board.count(j, W, c)
            total += (L + gap - D * j) * (more - full)
            full = more
    return total


def controls():
    tests = 0
    for m, W, v, c in [(5, 8, 2, 1), (7, 11, 5, 2), (9, 14, 7, 3)]:
        b = sd.Slab(m, W, v, c)
        support = [
            (sum(xs), sum(j * x for j, x in enumerate(xs)), xs[-1])
            for xs in product(range(v + 1), repeat=5)
            if sum(xs) <= v
        ]
        for D, A, gap in [(7, 8, 1), (4, 9, 5), (2, 9, 7), (2, 9, 4), (5, 11, 3)]:
            for d, w, q in [(1, 4, 1), (2, 5, 1), (2, 8, 2), (3, 7, 1)]:
                direct = 0
                for i in range(1, c + 1):
                    for degree, weight, last in support:
                        if degree + i * d > v or weight + i * w > W or last + i * q > c:
                            continue
                        length = m * A - i * (D * d + gap) - D * degree
                        direct += max(0, length + gap) - max(0, length)
                assert direct == loss(b, A, D, d, w, q, gap)
                tests += 1
    print("direct boundary counts", tests, flush=True)


def verify(i):
    A, l, one, many, reduce = PROFILES[i]
    den, m4, W4, v4, _, b, _, L4, r4, s4 = tq.base.fourth.PROFILES[i]
    k = N // den
    D = k - 1
    assert N % den == 0 and 6 <= k < A < sd.PROFILES[i][0] < N
    assert 4 <= l <= m4 and l**3 <= 108 * (l - 3) ** 2
    assert b >= 10 and 2 * v4 // l >= 2 and 10 * (v4 // l) + b * (W4 // l) >= 10 + 4 * b
    assert D * v4 < L4 and L4 + (l - 1) * (A - D) <= m4 * A
    primary = list(tq.base.fourth.layers(m4, W4, v4))
    assert sum(x[1] for x in primary) == r4
    assert sum(z * (L4 - D * j) for j, (z, _) in enumerate(primary)) == s4 > N * r4 + L4
    _, _, W, v, c, _, Z, P, _, _ = tq.PROFILES[i]
    m, r = 8000, sd.PROFILES[i][2]
    if i == 0:
        m, W, v, c = 7600, 5320, 10228, 855
        r, Z, P = 22064964410314402805, 10993448582938905, 68096142309897674788
    assert max(l * (10 * v4 + b * W4), 2 * W + v + 1, N) < tq.base.BLS
    board = sd.Slab(m, W, v, c).make()
    assert (board.r, board.z, board.moment) == (r, Z, P)
    cuts = []
    costs = []
    for q, limits in [(1, one), (2, many)]:
        for w, d in enumerate((*limits, 0), 4 * q):
            narrow = reduce and w == 8 and q == 2
            if d:
                if q == 1:
                    costs.append(sd.linear(A, k, d, w))
                else:
                    costs.append(min(sd.general(d, w, b2) for b2 in (None, *range(73))))
            boundary = max((w + 3) // 4, d + 1)
            if narrow:
                assert boundary <= 9
                cuts.append((10, 8, 2, False))
            cuts.append((boundary, w, q, narrow))

    def margin(a, cut):
        d, w, q, narrow = cut
        gap = a - D
        if narrow:
            gap += 1 - (gap - 1) ** 2 // N
        assert gap >= 0
        return m * a * Z - D * P - N * r - loss(board, a, D, d, w, q, gap)

    delta, cut = min((margin(A, cut), cut) for cut in cuts)
    assert delta > 0 and margin(A - 1, cut) <= 0
    if reduce:
        assert margin(A, (many[0] + 1, 8, 2, False)) <= 0
    # Each exceptional product costs at most n + 7 exceptional words
    # before a deletion in the strengthened test.
    extras = (N + 7) * (W4 // l + 1) if reduce else 0
    cost = ceil(max(costs))
    total = (
        tq.base.charge(den, A, W4, v4, l, b, W, v)
        + cost * Fraction(k * N, A) ** 4
        + extras
    )
    assert total < tq.base.BLS
    print(
        "rate",
        den,
        "safe",
        N - A,
        "gain",
        sd.PROFILES[i][0] - A,
        "cut",
        cut,
        "margin",
        delta,
        "multiplier",
        cost,
        "charge",
        ceil(total),
        flush=True,
    )


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled.")
    controls()
    for i in range(4):
        verify(i)
