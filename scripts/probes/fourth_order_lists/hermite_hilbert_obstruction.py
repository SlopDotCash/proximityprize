"""Raw Hermite rank checks for hermite-hilbert-obstruction.md."""

if __name__ == "__main__":
    import sys as _sys
    if len(_sys.argv) > 1:
        _sys.exit("usage: hermite_hilbert_obstruction.py")


from math import comb, isqrt
from types import SimpleNamespace

if __package__:
    from . import hermite_half as half
    from .triangular_count import I, LinearForm, count, rank
    from .triangular_profiles import dimensions
else:
    import hermite_half as half
    from triangular_count import I, LinearForm, count, rank
    from triangular_profiles import dimensions


N, D, A, PRIME = half.N, half.D, half.A, half.p.P
BUDGET = PRIME // 2**128
SPECS = half.p.specs
# Name, support, first rejection with cost A-D, first with exact greedy weights.
PROFILES = (
    ("Primary", SPECS["primary"], 725400278, 725400279),
    ("Light", half.LIGHT, 725332647, 725332647),
    ("Low contact", SPECS["light"], 725524806, 725524806),
    ("Middle", half.MIDDLE, 725156558, 725156558),
    ("Adaptive", SPECS["adaptive"], 725170230, 725170230),
    ("Linear", SPECS["linear"], 725178789, 725178789),
)


def check_family():
    v = max(spec[2] for _, spec, _, _ in PROFILES)
    radix = v + 1
    length = D * v + 1
    assert (N, D, A, v) == (2**30, 2**29 - 1, 723170000, 6897440)
    assert (PRIME - 1) % N == 0 and 4 < D < BUDGET < BUDGET + 1 < PRIME
    assert all(comb(D, i) % PRIME for i in (2, 3, 4))
    assert D < length and length + D < length * radix
    assert length * radix**3 == 1215127326118798834096596935813725761 < BUDGET
    # At any site even the largest possible parameter degree is too small.
    hits = N * length * radix**2
    assert hits < 2 * (BUDGET + 1)
    print("budget", BUDGET, "total hit ceiling", hits)
    johnson = isqrt(N * D)
    assert D < A <= johnson and 2 * johnson <= N + D and 4 * johnson + D <= 4 * N


def moments(W, v, c, C):
    return dimensions(SimpleNamespace(W=W, v=v, c=c), ((3, 2, C),))


def sum_nullities(W, v, c, C):
    """Count quotient monomials and positive powers of the quadratic together."""
    b, i, j, a, r, l = (LinearForm(e + (0,)) for e in I)
    x = i + j + a + r
    t = b + x
    w = i + 2 * j + 3 * a + 4 * r
    last = min(v // 2, W // 6, c, C // 10)
    box = [(0, v), (0, W), (0, W), (0, W), (0, c), (1, last)]
    cuts = [t + 2 * l - v, w + 6 * l - W, r + l - c, 3 * t + 2 * x + 10 * l - C]
    return count(box, cuts)


def check(name, spec, optimistic, exact):
    m, W, v, c, C = spec
    assert 0 < 4 * c <= W < m and 3 * v <= C and max(m, v) < PRIME
    z, total, weight = moments(W, v, c, C)
    local = rank(m, W, v, c, ((3, 2, C),))[2]
    cost = D * total - weight + N * local
    H = sum_nullities(W, v, c, C)
    assert 0 < H < m * z
    surplus = m * A * z - cost
    assert 0 < surplus < (A - D) * H
    for shift, threshold in ((0, optimistic), (4, exact)):
        assert A < threshold <= N
        assert threshold == (cost - (D - shift) * H) // (m * z - H) + 1
        for hits in (A, threshold - 1, threshold):
            rejects = m * hits * z - cost > (hits - D + shift) * H
            assert rejects == (hits == threshold)
    print(name, "Z", z, "local", local, "H", H, "first rejections", optimistic, exact)
    if name == "Primary":
        assert (z, H, surplus) == (
            50822371600969,
            3156320494289292,
            313956034383211693869739,
        )
        for l, expected in (
            (1, 640161521829),
            (40, 21308449435752),
            (41, 21737310265897),
        ):
            nullity = moments(W - 6 * l, v - 2 * l, c - l, C - 10 * l)[0]
            assert z - nullity == expected
            print("depth", l - 1, "rank", z - nullity)


def verify():
    if not __debug__:
        raise RuntimeError("Run with assertions enabled")
    check_family()
    for profile in PROFILES:
        check(*profile)


if __name__ == "__main__":
    verify()
