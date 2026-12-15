"""Exact certificates for the four MCA component bounds at length 2**30.

The interpolation and rank checks are integer computations. All degree charges
are rational. See docs/research/proximity-gap/mca-component-descent.md.
"""
import argparse

if __name__ == "__main__":
    argparse.ArgumentParser(description=__doc__, allow_abbrev=False).parse_args()

from fractions import Fraction
from itertools import permutations
from math import factorial

from probe_mca_prolonged_jets import capped, rank
from probe_mca_toric_graph import graph, volume4
from probe_sponsor_mca_shortened_jets import BLS, BUDGET, N

# m, initial index limit w, U2 exponent limit a, total jet degree v,
# height h, and any successive smaller index limits ending at degree v.
PROFILES = (
    (2, 732831885, (
        (221, 97, 46, 301, 642917, (95, 92, 87)),
        (235, 103, 43, 320, 309967, (102, 100, 97, 93)),
        (218, 97, 46, 297, 7997119, (96, 94, 91, 86)),
        (434, 197, 94, 592, 18742, (195, 193, 190, 187, 184, 180, 174, 166)),
    )),
    (4, 489139875, (
        (254, 161, 78, 461, 20444762, ()),
        (255, 160, 78, 464, 60177555, ()),
        (263, 165, 74, 478, 1553174, ()),
        (504, 322, 158, 918, 35153, ()),
    )),
    (8, 327012200, (
        (310, 241, 107, 754, 171819741, ()),
        (310, 240, 107, 755, 75267214, ()),
        (318, 246, 105, 774, 2673616, ()),
        (617, 481, 214, 1503, 75241, ()),
    )),
    (16, 219642612, (
        (384, 360, 147, 1254, 691683003, ()),
        (389, 365, 145, 1273, 11370029, ()),
        (762, 723, 294, 2493, 160610, ()),
    )),
)


def interpolation(k, agreement, row):
    m, w, a, v, h, tail = row
    assert (k - 1) * v < m * agreement < BLS and v <= k < BLS
    assert h < BLS and m + w < BLS
    assert len(tail) < v and h > v > w + 1 > 2 * (a + 1) > 2
    limits = (w,) * (v + 1 - len(tail)) + tail
    assert min(limits) >= 2 and tuple(sorted(limits, reverse=True)) == limits
    balance = 0
    for t, index in enumerate(limits):
        top = min(a, index // 2)
        # For each b2, count b1 directly. The remaining exponent b0 is forced.
        count = sum(1 + min(t - b2, index - 2 * b2) for b2 in range(min(t, top) + 1))
        assert count == capped(t, index + 1, top)
        columns = count * (m * agreement - (k - 1) * t)
        local = sum(rank(t, s, m, index, top) for s in range(-index, m - t))
        balance += (h + 1 - t) * (columns - N * local)
    assert balance > 0
    return balance


def mixed(*bodies):
    """Polarize the normalized volume and independently expand its monomials."""
    assert len(bodies) == 4
    assert all(h > v > w > 2 * a > 0 for h, v, w, a in bodies)
    ans = 0
    for mask in range(16):
        bounds = tuple(sum(bodies[j][i] for j in range(4) if mask >> j & 1) for i in range(4))
        ans += (-1) ** mask.bit_count() * volume4(*bounds)
    alt = 0
    for x, y, z, t in permutations(bodies):
        alt += 12 * x[3] * (y[2] - y[3]) * (z[0] * (2 * t[1] - t[2]) - z[1] * t[1])
        alt += x[2] * y[2] * z[2] * t[2] - x[3] * y[3] * z[3] * t[3]
        alt -= (x[2] - x[3]) * (y[2] - y[3]) * (z[2] - z[3]) * (t[2] - t[3])
    assert ans == alt and ans > 0 and ans % factorial(4) == 0
    return ans // factorial(4)


def tilted_graph(h, v, w, a, rows):
    """Shave the high-index, high-total-degree corner if the common factors permit."""
    def combined(row):
        _, initial, _, height_t, _, tail = row
        limits = (initial,) * (height_t + 1 - len(tail)) + tail
        return max(3 * t + index for t, index in enumerate(limits))

    s = min(map(combined, rows))
    c = graph(h, v, w, a)
    gap = w + 3 * v - s
    if gap <= 0:
        return c

    # Check each body in its late truncation chamber, including the collapsed Q0.
    bodies = ((h, v, w, a, 0, s),
              (h, v, w+1, a+1, 1, s+1),
              (h-1, v-1, w-1, a, 1, s-4))
    for hh, vv, ww, aa, bb, ss in bodies:
        assert aa > 2 * bb and hh > vv > ww > ss - 3 * vv > 2 * aa
        assert 3 * ww < ss - ww and ss >= 6
        assert hh - vv == h - v and ww + 3 * vv - ss == gap
    delta = (16 * a - 9) * ((h - v) * gap**2 + Fraction(gap**3, 9))

    # Check the coefficient by independent polarization of the removed volume.
    terms = (*bodies, bodies[-1], bodies[-1])
    removed = Fraction()
    for mask in range(32):
        H, V, W, A, B, S = (sum(terms[i][j] for i in range(5) if mask >> i & 1)
                            for j in range(6))
        E = W + 3 * V - S
        removed += (-1) ** (5 - mask.bit_count()) * B * (A - B) * (
            Fraction((H - V) * E**2, 6) + Fraction(E**3, 54))
    assert removed == delta and 0 < delta < c
    print(f"  tilted cap={s} graph saving={delta}")
    return c - delta


def bound(den, agreement, rows):
    k = N // den
    assert 4 <= k < agreement <= N and N % den == 0
    axes = tuple(zip(*(row[1:5] for row in rows)))
    w, a, v, h = map(min, axes)
    W, L, V, H = map(max, axes)
    u = Fraction(2 * k * N, agreement)
    assert k * (h - 1) >= N - agreement + 1 and u >= V
    assert h * u >= N - agreement + 1 and H < BLS
    assert h > v > w + 1 and w - 1 > 2 * a and a > 2
    regular = tilted_graph(h, v, w, a, rows) * k * (k - 1) * (k - 2)
    p = h, v, w + 1, a + 1
    singular = mixed(p, p, (h, v, w, a), (h - 1, v - 1, w - 2, a - 1))
    q = w + 1
    first = 3 * q * (h * (2 * v - q) - v**2) + q**3
    zero = 2 * h * v - v**2
    geom = u**2 + u + 1
    lower = 4 * h + (singular + first) * geom + zero * (u + 1)
    options = []
    for j, (_, wj, aj, vj, hj, _) in enumerate(rows):
        cut = hj, vj, wj + 1, aj + 1
        d = mixed(cut, cut, (hj, vj, wj, aj), (H, V, W, L))
        options.append((hj + d * geom, j, d))
    residual, pivot, degree = min(options)
    total = regular + lower + residual
    ceiling = -(-total.numerator // total.denominator)
    print(f"1/{den} A={agreement} primary={pivot + 1} residual degree={degree}")
    print(f"  regular={regular} total ceil={ceiling} room={BUDGET - ceiling}")
    assert ceiling <= BUDGET
    return N - agreement + 1


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Enable assertions for this certificate.")
    assert BUDGET == BLS // 2**128
    assert tuple(row[0] for row in PROFILES) == (2, 4, 8, 16)
    for den, agreement, rows in PROFILES:
        floor = bound(den, agreement, rows)
        for row in rows:
            print("  interpolation surplus", interpolation(N // den, agreement, row), flush=True)
        print(f"  first failure >= {floor}", flush=True)
