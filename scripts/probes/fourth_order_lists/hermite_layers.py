"""Check the bounded-height derivative filtration in hermite-layers.md."""

if __name__ == "__main__":
    import sys as _sys
    if len(_sys.argv) > 1:
        _sys.exit("usage: hermite_layers.py")


from functools import cache
from types import SimpleNamespace

if __package__:
    from .triangular_count import I, LinearForm, count, rank
    from .triangular_profiles import dimensions
else:
    from triangular_count import I, LinearForm, count, rank
    from triangular_profiles import dimensions

N = 1 << 30
D, A = N // 2 - 1, 723170000
M, W, V, C, H = 2480, 1843, 3317, 401, 11681
TILT = ((3, 2, H),)
Z = 50822371600969
COST = 90834015852885212596530261


@cache
def shifted(ell, d, w, q, grade):
    """Count all shifted supports at once and check the first layer separately."""
    J = min(b // s for b, s in ((V, d), (W, w), (C, q), (H, grade)) if s)
    assert 1 <= ell <= J and d >= 1 and min(w, q, grade) >= 0
    b, i, j, a, r, u = (LinearForm(e + (0,)) for e in I)
    x = i + j + a + r
    deg = x + b
    cuts = [
        deg + d * u - V,
        i + 2 * j + 3 * a + 4 * r + w * u - W,
        3 * deg + 2 * x + grade * u - H,
    ]
    if q:
        cuts.append(r + q * u - C)
    box = [(0, V), (0, W), (0, W), (0, W), (0, C)]
    total = count([*box, (ell, J)], cuts)
    first = count([*box, (ell, ell)], cuts)
    profile = SimpleNamespace(W=W - w * ell, v=V - d * ell, c=C - q * ell)
    assert first == dimensions(profile, ((3, 2, H - grade * ell),))[0]
    assert 0 < first <= total <= (J + 1 - ell) * first
    return J, first, total


def bound(hits, ell, d, w, q, grade):
    J, first, total = shifted(ell, d, w, q, grade)
    gamma, mA, k = hits - D + 4, M * hits, ell - 1
    bonus = k * gamma // 6
    L = mA - k * gamma + bonus
    assert 6 * L <= 6 * mA - 5 * k * gamma < 6 * (L + 1)
    assert 0 < mA - J * gamma <= L
    numer = L * Z - COST - gamma * total - bonus * first
    denom = (mA - J * gamma) * (1 + J // ell)
    denom += gamma * sum(1 + j // ell for j in range(k, J)) + bonus
    assert denom > 0
    p = -(-numer // denom)
    assert (p - 1) * denom < numer <= p * denom
    return p, L, J, first, total, numer, denom


def verify():
    if not __debug__:
        raise RuntimeError("Enable assertions")
    z, p, u = dimensions(SimpleNamespace(W=W, v=V, c=C), TILT)
    R = rank(M, W, V, C, TILT)[2]
    assert z == Z and D * p - u + N * R == COST
    for hits, w, expected in [
        (A, 12, 69085838),
        (723000000, 13, 90735012),
        (722500000, 16, 49384063),
        (722000000, 21, 11240098),
        (721500000, 33, 4146022),
        (721000000, 79, 486801),
    ]:
        d = (w + 3) // 4
        out = bound(hits, 1, d, w, 0, 5 * d)
        print("weight", hits, w, out, flush=True)
        assert out[0] == expected
    for args, expected in [
        ((16, 3, 12, 0, 15), 76917013),
        ((5, 38, 0, 0, 114), 280147),
        ((29, 40, 4, 1, 120), 373815241),
        ((40, 61, 4, 1, 183), 211804426),
        ((40, 7, 25, 1, 35), 1904644),
        ((40, 7, 28, 7, 35), 913892260),
    ]:
        out = bound(A, *args)
        print("powers", args, out, flush=True)
        assert out[0] == expected


if __name__ == "__main__":
    verify()
