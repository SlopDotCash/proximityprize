"""Degree and grade bounds at 722400000 agreements. See primary-7224.md."""

if __name__ == "__main__":
    import sys as _sys
    if len(_sys.argv) > 1:
        _sys.exit("usage: primary_7224.py")


from fractions import Fraction
from functools import cache
from math import ceil

if __package__:
    from . import primary_7225 as pr
    from . import residual_synthesis as rs
else:
    import primary_7225 as pr
    import residual_synthesis as rs

N, D, K, B = pr.N, pr.D, pr.K, pr.B
A = 722400000
G = A - D + 4
REMAINING = rs.REMAINING
DISCARDED = B + 1 - REMAINING
SURPLUS = 12121088541610331309573277001433569218
TOP = {8: 35, 9: 33, 10: 30, 11: 26, 12: 22, 13: 21}
# Upper bounds on grade minus three times total degree. Default to 2*w.
CAPS = {
    (8, 35): 10,
    (9, 33): 4,
    (9, 32): 13,
    (10, 30): 5,
    (10, 29): 14,
    (10, 28): 19,
    (11, 26): 11,
    (11, 25): 17,
    (11, 24): 21,
    (12, 22): 4,
}
TERMINAL = frozenset((q, w, d) for q, w, d in rs.TERMINAL if d <= TOP[min(w, 13)])


@cache
def margin(w, d, extra):
    """Spacing excess for shifts of at least (w,d,1,3*d+extra)."""
    m, W, v, c, h = pr.L_ROW
    grade = 3 * d + extra
    end = min(v // d, W // w, c, h // grade)
    b, i, j, a, r, l = (pr.hl.LinearForm(e + (0,)) for e in pr.hl.I)
    x = i + j + a + r
    t = b + x
    cuts = [
        t + d * l - v,
        i + 2 * j + 3 * a + 4 * r + w * l - W,
        3 * t + 2 * x + grade * l - h,
        r + l - c,
        3 * t + (3 * d + 1) * l - ((m * A + W + G) * 3 // D),
    ]
    box = [(0, v), (0, W), (0, W), (0, W), (0, c), (1, end)]
    mass = pr.hl.count(box, cuts)
    assert mass == pr.hl.count(box, cuts, k=100003) > 0
    return ceil(Fraction(SURPLUS, mass)) - G


def verify():
    if not __debug__:
        raise RuntimeError("Enable assertions")
    pr.population()
    assert rs.ap.A < A < pr.A and G == 185529093 and 3 * G > D
    assert REMAINING == 146759943553630590310599705471681762236
    assert pr.L_ROW == (480000, 353662, 645846, 66060, 2264404)
    z, _, _, _, cost = pr.prior.source(pr.L_ROW)
    assert pr.L_ROW[0] * A * z - cost == SURPLUS
    assert all(q >= 1 for q, _, _ in rs.TERMINAL)
    assert (
        TERMINAL
        == frozenset(
            (q, w, d)
            for q in (1, 2)
            for w in range(6 + 2 * q, 13)
            for d in range({8: 21, 9: 24}.get(w, 22), TOP[w] + 1)
        )
        and len(TERMINAL) == 55
    )
    assert CAPS.keys() <= {(w, d) for _, w, d in TERMINAL}
    assert all(0 <= cap < 2 * w for (w, _), cap in CAPS.items())
    degrees = {w: margin(w, d + 1, 0) for w, d in TOP.items()}
    grades = {key: margin(*key, cap + 1) for key, cap in CAPS.items()}
    print("degree margins", degrees, flush=True)
    print("grade margins", grades, flush=True)
    assert len(degrees) == 6 and min(degrees.values()) == 673791
    assert len(grades) == 10 and min(grades.values()) == 42473
    print("agreements, terminal triples, population", A, len(TERMINAL), REMAINING)
    return TERMINAL


if __name__ == "__main__":
    verify()
