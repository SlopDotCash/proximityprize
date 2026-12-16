"""Primary reduction at 722500000 hits. See primary-7225.md."""

from fractions import Fraction as F
from functools import cache
from math import ceil

if __package__:
    from . import primary_7228 as prior
    from . import residual_synthesis as rs
else:
    import primary_7228 as prior
    import residual_synthesis as rs

ap, ep, hl = prior.ap, prior.ep, prior.hl
K, N, D, B = prior.K, prior.N, prior.D, prior.B
A = 722500000
G = A - D + 4
L_ROW, X_ROW = prior.L_ROW, prior.X_ROW
SURPLUS = {
    L_ROW: 12757036155549714715410235225433569218,
    X_ROW: 11827446378078596948677226824400525978,
}
TOP = {
    (q, w): d
    for q, start, caps in [
        (1, 8, (33, 30, 27, 23, 17, 11, 4)),
        (2, 10, (27, 23, 18, 11, 4)),
        (3, 14, (3,)),
    ]
    for w, d in enumerate(caps, start)
}
LOW = {
    (q, w): d
    for q, start, caps in [(1, 8, (21, 24, 22, 22)), (2, 10, (22, 22))]
    for w, d in enumerate(caps, start)
}
TERMINAL = frozenset(
    (q, w, d) for (q, w), lo in LOW.items() for d in range(lo, TOP[q, w] + 1)
)
REMAINING = 146759943553630590310599705471681762236
DISCARDED = B + 1 - REMAINING


@cache
def margin(agreements, d, w, q):
    """Ceiling of W spacing minus the allowed spacing."""
    row = L_ROW if q == 1 else X_ROW
    gamma = agreements - D + 4
    m, weight, v, c, h = row
    grade = max(3 * d, 5 * ((w + 3) // 4), 5 * ((w - q + 2) // 3))
    end = min(v // d, weight // w, c // q, h // grade)
    b, i, j, a, r, l = (hl.LinearForm(e + (0,)) for e in hl.I)
    x = i + j + a + r
    t = b + x
    cuts = [
        t + d * l - v,
        i + 2 * j + 3 * a + 4 * r + w * l - weight,
        3 * t + 2 * x + grade * l - h,
        r + q * l - c,
    ]
    cuts.append(3 * t + (3 * d + 1) * l - ((m * agreements + weight + gamma) * 3 // D))
    box = [(0, v), (0, weight), (0, weight), (0, weight), (0, c), (1, end)]
    count = hl.count(box, cuts)
    assert count == hl.count(box, cuts, k=100003) > 0
    z, _, _, _, cost = prior.source(row)
    assert m * A * z - cost == SURPLUS[row]
    return ceil(F(m * agreements * z - cost, count)) - gamma


def population():
    assert (ap.A, A, N, K, D, G) == (
        722000000,
        722500000,
        2**30,
        2**29,
        2**29 - 1,
        185629093,
    )
    assert rs.REMAINING == REMAINING and len(rs.TERMINAL) == 268
    m, y, x, c, h = tuple(map(max, zip(*SURPLUS)))
    assert (m, y, x, c, h) == (480000, 353662, 646316, 66060, 2269006)
    assert all(row[0] == m for row in SURPLUS) and m * N + 5 < B and 3 * G > D
    assert max(
        (ceil(ep.GRAPH * ep.phi(max(ap.DEGREES[w - 4], w + 1), w, x, y)), w)
        for w in range(4, 18)
    ) == (2658162900055927722120465083834651990, 15)
    assert x < K - 2600 and 120 * DISCARDED < B * 2**128
    assert 2658162900055927722120465083834651990 < REMAINING


def verify(agreements=A):
    if not __debug__:
        raise RuntimeError("Enable assertions")
    assert type(agreements) is int and A <= agreements <= N
    population()
    margins = {(q, w): margin(A, d + 1, w, q) for (q, w), d in TOP.items()}
    print("first excluded margins", margins, flush=True)
    assert min(margins.values()) == 274286
    kept = frozenset((q, w, d) for q, w, d in rs.TERMINAL if d <= TOP[q, min(w, 14)])
    assert kept == TERMINAL and len(kept) == 36
    if agreements > A:
        for q, w in sorted(LOW):
            if agreements == 722600000:
                d = {(1, 8): 30, (1, 9): 27, (1, 10): 24, (2, 10): 23}.get((q, w), 21)
                assert margin(agreements, d + 1, w, q) > 0
            else:
                d = TOP[q, w]
                while d >= LOW[q, w] and margin(agreements, d, w, q) > 0:
                    d -= 1
            kept = frozenset(r for r in kept if r[:2] != (q, w) or r[2] <= d)
            print("last degree, weight, upper degree", q, w, d, flush=True)
    if agreements == 722600000:
        assert len(kept) == 19
    print("agreements, terminal triples, population", agreements, len(kept), REMAINING)
    return kept



def _plain_int(value):
    """Parse only a plain signed decimal integer spelling."""
    digits = value[1:] if value.startswith("-") else value
    if not digits or not digits.isascii() or not digits.isdigit():
        raise ValueError(f"invalid plain integer value: {value!r}")
    return int(value)


if __name__ == "__main__":
    import argparse

    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("agreements", type=_plain_int, nargs="?", default=A)
    agreements = parser.parse_args().agreements
    if not A <= agreements <= N:
        parser.error(f"agreements must be between {A} and {N}")
    verify(agreements)
