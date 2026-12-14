"""Exact half-rate replay with the trace of the degree-nine factor."""

if __name__ == "__main__":
    import sys as _sys
    if len(_sys.argv) > 1:
        _sys.exit("usage: trace_half.py")

from fractions import Fraction as Q
from unittest.mock import patch

if __package__:
    from . import shift_half as s
else:
    import shift_half as s

h, p, N, D, B, HIGH = s.h, s.p, s.N, s.D, s.B, s.HIGH
A = 723236450
BANDS = (*s.BANDS[:2], (57, 457900000, Q(6, 5)))
E = 536000000


def trace():
    """Charge the loss of each site missing the trace and of residual height."""
    q = 30
    c = q * Q(61, 100)**2
    linear = 9 - 2 * q * Q(61, 100)
    w = Q(244, 100) + Q(4, q)
    cost = Q(59, 100)
    assert w >= 1 + cost
    for j, top in enumerate((9, 13, 15, 17, 18, 19, 21)):
        for missing in (0, 1):
            g = top - (missing if j < 2 else 0)
            assert c + w*j - cost*missing >= (g - linear)**2 / (4*q)
    reserve = (
        15 * D + A - h.GAP - 4 + E
        + cost * (A-D)
        - (c*N + linear*A + q*h.MOMENT*N + w*(D+E))
    )
    assert reserve > 0
    print("trace reserve", reserve)
    return int(reserve)


def verify():
    if not __debug__:
        raise RuntimeError("enable assertions")
    gamma = A-D+4
    eta = p.gb.ci.fi.gamma(A,D) + 8
    saved = h.check_local
    skipped = []

    def local(r, part, weights):
        grade = max(48, 3*(r+sum(part))+2*r)
        if grade != 57:
            return saved(r, part, weights)
        skipped.append((r, part))
        return reserve, r, part, E

    def cap(sp, cell, *args, **kwargs):
        if cell == (21, 7, 1, 63):
            sp = HIGH
        return compare(sp, cell, *args, **kwargs)

    compare = h.compare
    with (
        patch.multiple(h, A=A, gamma=gamma, eta=eta, alpha=Q(A,N), BANDS=BANDS,
                       GAP=4200000, MOMENT=Q(453960,10**6), check_local=local, compare=cap),
        patch.multiple(p, A=A, gamma=gamma, delta=A-D, eta=eta),
        patch.object(s, "BANDS", BANDS),
    ):
        reserve = trace()
        h.compare(HIGH, (16,8,1,57), E, Q(4,3))
        h.compare(HIGH, (16,8,1,58), 457900000, Q(6,5))
        H = s.retained()
        print("trace cases", skipped)
        assert all(r==6 and sum(part)==9 for r, part in skipped)
        assert len(skipped)==5
        ordinary = p.population(H)
        assert ordinary < B
        h.ordinary(Q(9,26))
        s.degree_ten()
        p.hh.local()
        h.quadratic()
        h.stopped("linear", (17,8,1,51),55,204800,140000000,Q(3,5),Q(1,20000),126000000)
        h.stopped("adaptive", (15,8,2,45),49,15360,140000000,Q(3,5),Q(1,20000),55000000)
        h.stopped("linear", (11,9,1,33),44,179200,505000000,Q(9,7),Q(13,100000),85000000)
        print("safe, population", N-A, ordinary)


if __name__ == "__main__":
    verify()
