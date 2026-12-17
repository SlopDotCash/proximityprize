"""Integer checks for the primary window, polar sums and common powers.

Run from the repository root, Python 3.12+ with assertions enabled.
The terminal certificate is checked separately.
"""

from fractions import Fraction as Q

import probe_mca_clipped_rank as c
import probe_mca_polar_orders as p

if not __debug__:
    raise SystemExit("Run with assertions enabled")

A = p.A = 727_860_000
p.GAMMA = A - p.D
p.THETA = Q(p.N * p.K, A)
p.C1 = 2 * p.THETA + 1
p.C2 = 3 * p.THETA**2 + p.C1
H = p.H = 13_557
PRIMARY = p.PRIMARY = c.Shape(150, 203, 88, 24, 49, 39, 81, 255)
T = p.AUX
ROWS = (*p.ROWS[:-1], (88, *p.ROWS[-1][1:]))
DEGREES = (46, 44, 41, 38, 36, 33, 30, 26, 21, 15, 7)


def quotient(h, a, d, w, level):
    """A monomial upper bound after division by the common product power."""
    h -= level * a
    limit = T.m * A - 1 - (level - 1) * p.GAMMA
    v = min(T.v, limit // p.D) - level * d
    cap = T.rounded - level * max(d, 2 * ((w + 2) // 3))
    index = T.w - level * w
    last = T.last - level
    double = T.double - 2 * level
    pair = T.pair - level
    high = T.high - 3 * level
    if min(h, v, cap, index, last, double, pair, high) < 0:
        return 0
    diff = [0] * (index + 2)
    for j, ell, width in c.pairs(index, last, double, pair, high):
        diff[j + ell] += 1
        diff[j + ell + width + 1] -= 1
    result = triples = 0
    for x in range(min(index, v, h, cap // 2) + 1):
        triples += diff[x]
        end = min(v, h, cap - x)
        result += triples * (end - x + 1) * (2 * h + 2 - x - end) // 2
    return result


def corner(h, a, d, w):
    _, net = p.system(T, h)
    last = min(h // a, T.v // d, T.w // w, T.last)
    total = sum(quotient(h, a, d, w, L) for L in range(1, last + 1))
    gap = net - p.GAMMA * total
    print("exclude", h, a, d, w, total, gap, flush=True)
    assert gap > 0
    return gap


def main():
    assert p.K > 7 * H and p.D * PRIMARY.v < PRIMARY.m * A
    assert T.v * p.D >= T.m * A > (T.v - 1) * p.D
    assert p.system(PRIMARY, H - 1)[1] <= 0 < p.system(PRIMARY, H)[1]
    print("primary", p.moments(PRIMARY), p.system(PRIMARY, H), flush=True)
    print("auxiliary", p.moments(T), flush=True)
    lower = ppm = 0
    for row in ROWS:
        assert lower <= row[0] <= PRIMARY.w
        ppm = max(ppm, p.reduction(row, PRIMARY.w - lower))
        lower = row[0] + 1
    assert lower == PRIMARY.w + 1
    assert all(s <= b for s, b in zip(DEGREES, p.DEGREES, strict=True))
    assert list(DEGREES) == sorted(DEGREES, reverse=True)
    surpluses = [corner(125000, 5, 5, 14), corner(24000, 1601, 1, 3)]
    for w, d in enumerate(DEGREES, 3):
        surpluses.append(corner(125000, d + 1, d + 1, w))
    assert ppm == 988647 and min(surpluses) == 1528869246677739583169
    assert p.system(PRIMARY, H) == (44759015948, 17110447414200)
    print("max ppm", ppm, "min surplus", min(surpluses), flush=True)


if __name__ == "__main__":
    main()
