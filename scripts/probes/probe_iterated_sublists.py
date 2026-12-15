"""Integer checks for iterated-sublists.md."""

import argparse
from bisect import bisect_right
from itertools import pairwise
from math import comb

if __package__:
    from .probe_overlapping_sublists import A, B, D, N, bound
else:
    from probe_overlapping_sublists import A, B, D, N, bound

SCALE = 10**10


class Hull:
    """Lower convex envelope of (tick / SCALE, cap / size) with a flat tail."""

    def __init__(self, cap, points):
        vertices = []
        for z, k in points:
            if vertices and z == vertices[-1][0]:
                vertices.pop()
            while len(vertices) >= 2:
                (x, i), (y, j) = vertices[-2:]
                if (j - i) * k * (z - y) > (k - j) * i * (y - x):
                    break
                vertices.pop()
            vertices.append((z, k))
        assert all(a < b and i < j for (a, i), (b, j) in pairwise(vertices))
        self.vertices = vertices
        self.cap = cap
        self.ticks = [x for x, _ in vertices]
        self.lines = []
        for (x, i), (y, j) in pairwise(vertices):
            self.lines.append(
                (cap * (j * y - i * x), cap * (j - i) * SCALE, i * j * (y - x))
            )
        self.lines.append((1, 0, 1))
        assert vertices[-1][1] == cap
        for x, i in vertices:
            u, v = self.value(x, SCALE)
            assert u * i == v * cap
        for x, i in points:
            u, v = self.value(x, SCALE)
            assert u * i <= v * cap

    def value(self, num, den):
        """Use ticks only to select the edge. Evaluate at the exact ratio."""
        i = bisect_right(self.ticks, num * SCALE // den) - 1
        assert i >= 0
        j, c, d = self.lines[i]
        return j * den - c * num, d * den


def next_hull(r, s, H, depth):
    cap = comb(r + s, r)
    if r == 1:
        return Hull(cap, [((i - 1) * SCALE // s, i) for i in range(2, cap + 1)])
    if s == 1:
        return Hull(cap, [(SCALE, cap)])
    if r == s == 2:
        return Hull(
            cap, [(SCALE // 2, 3), (3 * SCALE // 4, 4), (4 * SCALE // 5, 5), (SCALE, 6)]
        )
    left, right = H[r - 1, s], H[s - 1, r]
    L, R = left.cap, right.cap
    assert L + R == cap

    def possible(t, m):
        u, v = left.value(t, SCALE)
        if m * u <= L * v:
            return True
        an = L * s * t * v
        ad = SCALE * (m * u - L * v)
        if an < ad:
            return False
        f, h = right.value(an, r * ad)
        return m * s * t * f * ad <= R * (an * SCALE + ad * s * t) * h

    points = [(SCALE // s, 1)]
    m = 2
    while m <= cap:
        lo, hi = SCALE // s, SCALE + 1
        while hi - lo > 1:
            t = (lo + hi) // 2
            if possible(t, m):
                hi = t
            else:
                lo = t
        # Test the smallest population in the group, charge the largest.
        end = min(cap, m + m // 90) if r + s > depth else m
        points.append((lo, end))
        m = end + 1
    return Hull(cap, points)


# Each entry gives depth, intercept numerator, slope magnitude numerator, denominator.
LINES = (
    (4, 8, 6, 3),
    (16, 12681212883625, 7150000000000, 5740251777549),
    (16, 64000000016, 80000000000, 14000000007),
    (24, 1739130433, 5000000000, 181159420),
    (24, 6956521740, 40000000000, 434782609),
)
CUTOFFS = (547119957, 557913731, 580409238, 633236802)


DEEP_LINES = (
    (18, 75356185991, 42500000000, 34091531894),
    (18, 101098104058962, 123150000000000, 22412988183173),
)


def verify_lines(lines, exact_depth):
    hulls = {}
    for total in range(2, 25):
        for r in range(1, total):
            hulls[r, total - r] = next_hull(r, total - r, hulls, exact_depth)
    for depth, j, c, d in lines:
        assert j <= d * depth and j - c <= d
        for r in range(2, depth):
            hull = hulls[r, depth - r]
            assert all(
                (j * SCALE - c * x) * i <= d * hull.cap * SCALE
                for x, i in hull.vertices
            ), (depth, r, j)
        for s in range(depth - 1, 134):
            assert all(
                (j * s - c * (i - 1)) * i <= d * s * (s + 1) for i in range(2, s + 2)
            )


def cap(total, r, hits, lines=LINES):
    s = total - r
    h, w = (
        (hits, r * (hits - D))
        if hits * s <= (N - hits) * r
        else (N - hits, s * (hits - D))
    )
    answer = bound(total, r, hits)
    for _, j, c, d in lines:
        if j * w > c * h:
            answer = min(answer, comb(total, r) * d * w // (j * w - c * h))
    return answer


def verify(deep=False):
    if not __debug__:
        raise RuntimeError("Enable assertions")
    assert (N, D, A, B) == (
        2**30,
        2**29 - 1,
        549453955,
        154095187621958656428822154526901524485,
    )
    certificates = LINES + DEEP_LINES if deep else LINES
    cutoffs = (547115868, 557709030, *CUTOFFS[2:]) if deep else CUTOFFS
    verify_lines(certificates, 18 if deep else 16)
    for lines in (LINES[:1], certificates):
        survivors = [r for r in range(1, 132) if cap(132, r, A, lines) > B]
        print("sum 132 remaining splits", survivors)
        assert survivors == list(range(61, 72))
    for total, hits in enumerate(cutoffs, 131):
        before, after = (
            max((cap(total, r, a, certificates), r) for r in range(1, total))
            for a in (hits - 1, hits)
        )
        print(total, hits, before, after)
        assert before[0] > B >= after[0]


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__, allow_abbrev=False)
    parser.add_argument(
        "--deep",
        action="store_true",
        help="extend individual population checks through sum 18",
    )
    verify(parser.parse_args().deep)
