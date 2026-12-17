"""Integer pivot identities, compressed fibers, direct ranks and summation checks."""

import unittest
from collections import Counter
from itertools import product
from math import comb, prod
from random import Random

if __package__:
    from . import monge_planes as mp
    from . import taylor_compression as tc
    from . import test_coupled_incidence as control
else:
    import monge_planes as mp
    import taylor_compression as tc
    import test_coupled_incidence as control


if not __debug__:
    raise RuntimeError("Certificate checks require assertions")


def wt(e):
    i, j, a, r = e
    return i + 2 * j + 3 * a + 4 * r


def compress(points):
    for k in reversed(range(4)):
        sizes = Counter(p[:k] + p[k + 1 :] for p in points)
        points = {p[:k] + (v,) + p[k:] for p, n in sizes.items() for v in range(n)}
    return points


# Check every support and expansion before keeping just the index and caps.
# Caps are (t,W,M,c), index is (i,j,a,r).
def factor(e, caps, *terms):
    for _, pt in terms:
        x, b, h, k = pt
        assert (
            caps[0] >= x >= b >= h >= k >= 0
            and caps[2] <= sum(pt) <= caps[1]
            and k <= caps[3]
        )
    # Expand at (1,1,1,1) over the integers.
    f = Counter()
    for z, pt in terms:
        for s in product(*(range(v + 1) for v in pt)):
            f[s] += z * prod(comb(v, k) for v, k in zip(pt, s))
    assert min((s for s, v in f.items() if v), key=lambda s: (wt(s), s[::-1])) == e
    assert f[e] == 1
    return e, caps


X = factor((1, 0, 0, 0), (1, 1, 0, 0), (1, (1, 0, 0, 0)), (-1, (0, 0, 0, 0)))
B = factor((0, 1, 0, 0), (1, 2, 1, 0), (1, (1, 1, 0, 0)), (-1, (1, 0, 0, 0)))
H = factor((0, 0, 1, 0), (1, 3, 2, 0), (1, (1, 1, 1, 0)), (-1, (1, 1, 0, 0)))
J = factor((0, 0, 1, 0), (2, 6, 6, 1), (1, (2, 2, 2, 0)), (-1, (2, 2, 1, 1)))
K = factor((0, 0, 0, 1), (1, 4, 3, 1), (1, (1, 1, 1, 1)), (-1, (1, 1, 1, 0)))


def slot(s, n, i, j, *terms):
    W = 1 + s + n + j
    return factor((i, j, 0, 0), (1 + i + j, W, W, int(n > 2 - s)), *terms)


Z = [
    slot(0, 0, 0, 0, (1, (1, 0, 0, 0))),
    slot(0, 1, 1, 0, (1, (2, 0, 0, 0)), (-1, (1, 1, 0, 0))),
    slot(0, 2, 2, 0, (1, (3, 0, 0, 0)), (-2, (2, 1, 0, 0)), (1, (1, 1, 1, 0))),
    slot(
        0,
        3,
        3,
        0,
        (1, (4, 0, 0, 0)),
        (-3, (3, 1, 0, 0)),
        (2, (2, 1, 1, 0)),
        (1, (2, 2, 0, 0)),
        (-1, (1, 1, 1, 1)),
    ),
]
A = {
    (0, 0, 0): slot(1, 0, 0, 0, (1, (1, 1, 0, 0))),
    (1, 0, 0): slot(1, 1, 0, 0, (1, (1, 1, 1, 0))),
    (1, 1, 0): slot(1, 1, 1, 0, (1, (2, 1, 0, 0)), (-1, (1, 1, 1, 0))),
    (1, 0, 1): slot(1, 1, 0, 1, (1, (2, 2, 0, 0)), (-1, (2, 1, 1, 0))),
    (2, 0, 0): slot(1, 2, 0, 0, (1, (1, 1, 1, 1))),
    (2, 1, 0): slot(1, 2, 1, 0, (1, (2, 1, 1, 0)), (-1, (1, 1, 1, 1))),
    (2, 0, 1): slot(1, 2, 0, 1, (1, (2, 2, 1, 0)), (-1, (2, 1, 1, 1))),
    (2, 2, 0): slot(
        1, 2, 2, 0, (1, (3, 1, 0, 0)), (-2, (2, 1, 1, 0)), (1, (1, 1, 1, 1))
    ),
    (2, 1, 1): slot(
        1,
        2,
        1,
        1,
        (1, (3, 2, 0, 0)),
        (-1, (3, 1, 1, 0)),
        (-1, (2, 2, 1, 0)),
        (1, (2, 1, 1, 1)),
    ),
    (2, 0, 2): slot(
        1,
        2,
        0,
        2,
        (1, (3, 3, 0, 0)),
        (-2, (3, 2, 1, 0)),
        (1, (3, 1, 1, 1)),
        (1, (2, 2, 2, 0)),
        (-1, (2, 2, 1, 1)),
    ),
}


def build(params, e):
    t, W, M, c = params
    i, j, a, r = e
    q = W - M - r
    g = max(0, a - q)
    L, R = tc.limits(t, W, M, c, j, a, r)
    assert 0 <= q and c >= r + g and L + i <= R
    u = L - j - a - r
    v = min(u, W - 2 * r - a - g - L - i - j - a - r)
    assert u >= v >= g
    factors = [K] * r + [J] * g + [H] * (a - g)
    u -= g
    v -= g
    c -= r + g
    M -= 3 * r + 2 * a + 4 * g
    n = max(0, M - j - u - v)
    na = min(n, v + min(v, c))
    nz = n - na
    assert 0 <= nz <= min(i, 2 * (u - v) + min(u, c) - min(v, c))
    i -= nz
    for pos in range(u):
        if pos < v:
            size = min(na, 1 + int(pos < c))
            na -= size
            m = min(size, i)
            i -= m
            b = min(size - m, j)
            j -= b
            factors.append(A[size, m, b])
        else:
            size = min(nz, 2 + int(pos < c))
            nz -= size
            factors.append(Z[size])
    factors.extend([X] * i + [B] * j)
    assert na == nz == 0
    assert tuple(sum(f[0][k] for f in factors) for k in range(4)) == e
    caps = tuple(sum(f[1][k] for f in factors) for k in range(4))
    assert (
        caps[0] <= t and caps[1] <= W and caps[2] >= params[2] and caps[3] <= params[3]
    )
    return factors


class TestCompression(unittest.TestCase):
    def test_fibers_and_products(self):
        for W in range(13):
            for M, t, c in product(range(W + 1), range(W + 2), range(W // 4 + 2)):
                params = t, W, M, c
                points = control.points(*params)
                pivots = compress(points)
                predicted = {
                    (i, j, a, r)
                    for j, a, r, n in tc.widths(*params, W + 1)
                    for i in range(n)
                }
                self.assertEqual(len(points), len(predicted), params)
                self.assertEqual(pivots, predicted, params)
                for e in pivots:
                    build(params, e)

    def test_matrices(self):
        for t, W, M, c, y, expected in [
            (4, 8, 6, 2, 8, 21),
            (9, 7, 5, 1, 7, 25),
            (14, 40, 35, 5, 14, 105),
        ]:
            params = t, W, M, c
            points = control.points(*params)
            # All monomials, before imposing any degree or cap constraint.
            cols = [
                (i, j, a, r)
                for r in range((y - 1) // 4 + 1)
                for a in range((y - 1 - 4 * r) // 3 + 1)
                for j in range((y - 1 - 4 * r - 3 * a) // 2 + 1)
                for i in range(y - 4 * r - 3 * a - 2 * j)
            ]
            self.assertEqual(tc.exact(*params, y), expected)
            self.assertEqual(
                control.rank([[control.monomial(p, e) for e in cols] for p in points]),
                expected,
            )
            for prime in (2, 3):
                self.assertEqual(
                    control.rank(
                        [
                            [prod(comb(x, d) for x, d in zip(p, e)) for e in cols]
                            for p in points
                        ],
                        prime,
                    ),
                    expected,
                )

    def test_taylor(self):
        for m, W, V, c in [(1, 5, 4, 0), (4, 8, 11, 2), (9, 7, 12, 1), (8, 10, 13, 3)]:
            total = 0
            for t, base in enumerate(mp.base_layers(mp.tq.Board(m, W, V, c))):
                estimate = base + sum(
                    tc.exact(t, W, m + y - t, c, y)
                    for y in range(max(1, t - m + 1), min(W, W + t - m) + 1)
                )
                self.assertEqual(estimate, mp.tq.direct(m, t, W, c)[1], (m, t, W, c))
                total += estimate - base
            self.assertEqual(
                total, sum(tc.layer(m, W, V, c, M) for M in range(1, W + 1))
            )

    def test_progression(self):
        for b, d, n in product(range(-20, 21), range(-5, 6), range(16)):
            self.assertEqual(
                tc.progression(b, d, n),
                sum(comb(max(0, b + k * d) + 1, 2) for k in range(n)),
            )

    def check_layer(self, m, W, V, c, M):
        expected = sum(
            tc.exact(m + y - M, W, M, c, y)
            for y in range(1, W + 1)
            if 0 <= m + y - M <= V
        )
        self.assertEqual(tc.layer(m, W, V, c, M), expected, (m, W, V, c, M))

    def test_layers(self):
        for W in range(1, 17):
            for m, V in [
                (1, W),
                (W, W + 3),
                (W // 2 + 1, 2 * W),
                (W + 2, 2 * W),
                (2 * W, 2 * W - 1),
            ]:
                for c, M in product(range(W // 4 + 1), range(1, W + 1)):
                    self.check_layer(m, W, V, c, M)
        rng = Random(6305)
        for _ in range(200):
            W = rng.randint(17, 64)
            M = rng.randint(1, W)
            m = rng.randint(1, 2 * W)
            V = rng.randint(m, m + W)
            self.check_layer(m, W, V, rng.randint(0, W // 3 + 2), M)


if __name__ == "__main__":
    unittest.main()
