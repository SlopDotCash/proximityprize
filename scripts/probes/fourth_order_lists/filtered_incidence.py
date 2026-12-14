"""Reproduce filtered-incidence.md with Python 3 and a C++17 compiler."""

if __name__ == "__main__":
    import sys as _sys
    if len(_sys.argv) > 1:
        _sys.exit("usage: filtered_incidence.py")


from fractions import Fraction
from functools import lru_cache
from math import ceil, comb, factorial, isqrt

if __package__:
    from . import adaptive_planes as ap
    from . import hit_miss_contact as hm
else:
    import adaptive_planes as ap
    import hit_miss_contact as hm

N = hm.N
# A, primary (m,W,v,l,b), auxiliary (m,W,v,c), residual degree limits
# for last degree one (weights from four) and two (weights from eight).
# A zero in the second tuple denotes complete removal using high sites.
PROFILES = (
    (724501697, (2330, 1601, 3110, 40, 47), (7600, 5320, 10187, 855),
     (20, 18, 14, 8), ()),
    (476187979, (2330, 2202, 4099, 45, 46), (8000, 7520, 14191, 1128),
     (26, 24, 21, 18, 13, 7), (0, 4)),
    (313671439, (2850, 3249, 6575, 64, 52), (8000, 9040, 18696, 1020),
     (33, 31, 28, 25, 22, 17, 10), (0, 5)),
    (207687292, (2850, 3734, 8642, 67, 68), (8000, 10600, 24758, 1248),
     (41, 39, 36, 33, 29, 24, 17, 9), (21, 14, 7)),
)


@lru_cache(None)
def volume(j, d, w):
    """Normalized degree in dimension four after j-3 initial cuts."""
    assert 3 <= j <= 5 and 4 <= w <= 4 * d
    D, W = max(d - 1, 1), w - 3

    def term(i):
        z = max(0, W - i * D)
        return (z**4, (w - i*d) * z**4, (w - i*d) * (w + 1 - i*d) * z**4)[j - 3]

    main = (
        4 * D * W**3,
        d * W**4 + 4 * w * D * W**3,
        d * (2*w + 1) * W**4 + 4 * w * (w+1) * D * W**3,
    )[j - 3]
    value = main - sum(
        Fraction(term(0) + (-1)**i * comb(j, i) * term(i), i)
        for i in range(1, j + 1)
    )
    assert value >= 0
    return value / factorial(j)


def cost(A, k, one, two):
    """Test actual degrees separately, including every two-factor split."""
    def linear(d, w):
        assert k * (d + 1) < hm.tq.base.BLS
        return max(volume(3, d, w), Fraction(A, N) * volume(4, d, w) if w >= 7 else 0)

    values = []
    for w, top in enumerate(one, 4):
        for d in range((w+3)//4, top+1):
            values.append((linear(d, w), ("one", d, w)))
    assert len(two) <= 4
    for w, top in enumerate(two, 8):
        for d in range((w+3)//4, top+1):
            values.append((volume(5, d, w), ("two", d, w)))
            for s in range(4, w-3):
                for h in range((s+3)//4, d+1-(w-s+3)//4):
                    values.append((linear(h, s) + linear(d-h, w-s), ("split", d, w, h, s)))
    return max(values)


def gamma(A, D):
    delta = A - D
    assert N % 2 == 0 and 0 < delta < N//4 and 9 <= N * (N - delta)
    return 2 * delta - N//2 + isqrt(N*N - 4*N*delta + 4)//2


def verify(i, binary):
    A, primary, auxiliary, one, two = PROFILES[i]
    m4, W4, v4, l, b = primary
    m, W, v, c = auxiliary
    den = 2 ** (i + 1)
    k = N // den
    D = k - 1
    assert N % den == 0 and 6 <= k < A < hm.PROFILES[i][0] < N
    assert 4 <= l <= m4 and l**3 <= 108 * (l-3)**2
    assert b >= 10 and 2*v4//l >= 2 and 10*(v4//l) + b*(W4//l) >= 10 + 4*b
    assert max(l*(10*v4+b*W4), 2*W+v+1, 2*W4+v4+1, N) < hm.tq.base.BLS
    first = ap.PlaneBoard(m4, W4, v4, W4//4).recompute(binary)
    L = (D * first.moment + N * first.r) // (first.z - 1) + 1
    source = L * first.z - D * first.moment
    assert D*v4 < L and L + (l-1)*(A-D) <= m4*A and source > N*first.r + L
    board = ap.PlaneBoard(m, W, v, c).recompute(binary)

    # Each cut covers all larger degrees at this weight. The final
    # cut for each last degree also covers every larger weight.
    cuts = []
    for q, limits in [(1, one), (2, two)]:
        for w, d in enumerate(limits, 4*q):
            if d == 0:
                assert (q, w) == (2, 8)
                cuts += [(2, 8, 2, True), (12, 8, 2, False)]
            else:
                assert 4*d >= w
                cuts.append((d+1, w, q, False))
        w = 4*q + len(limits)
        cuts.append(((w+3)//4, w, q, False))

    # Keep the primary coarse degree. For the auxiliary, each derivative
    # saves one X power per derivative order on polynomial substitution.
    assert D*v <= m*A
    weight = W*board.z - sum(board.count(v, u, c) for u in range(W))
    assert 0 <= weight <= W*board.z

    def loss(a, cut):
        d, w, q, sharp = cut
        gap = gamma(a, D) + 8 if sharp else a-D + 4
        return hm.loss(board, a, D, d, w, q, gap, shift=W)

    def surplus(a):
        return m*a*board.z - D*board.moment + weight - N*board.r

    max_loss, worst = max((loss(A, cut), cut) for cut in cuts)
    assert max_loss < surplus(A)
    assert (loss(A-1, worst) >= surplus(A-1)
            or L + (l-1)*(A-1-D) > m4*(A-1))
    multiplier, extremal = cost(A, k, one, two)
    extras = (1 + W4//l)*N**2 if 0 in two else 0
    total = (
        hm.tq.base.charge(den, A, W4, v4, l, b, W, v)
        + ceil(multiplier) * Fraction(k*N, A)**4
        + extras
    )
    assert total < hm.tq.base.BLS
    print("rate", den, "first failure >=", N-A+1, "gain", hm.PROFILES[i][0]-A,
          "critical cut", worst, "surplus", surplus(A)-max_loss, flush=True)
    print("primary", L, first.r, source, "auxiliary", board.r, board.z, board.moment,
          "weight", weight, "loss", max_loss, "cost", ceil(multiplier), extremal,
          "extras", extras, "total", ceil(total), flush=True)


if __name__ == "__main__":
    with ap.compile_counter() as exe:
        ap.controls(exe)
        for index in range(4):
            verify(index, exe)
