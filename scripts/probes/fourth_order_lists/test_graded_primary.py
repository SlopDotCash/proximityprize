"""Check degree derivatives, cofactor extrema and the interpolation loss."""

import itertools
import unittest
from fractions import Fraction as F

if __package__:
    from . import graded_primary as v
else:
    import graded_primary as v


class Controls(unittest.TestCase):
    def test_volume_gradients_all_chambers(self):
        for d, w in ((20, 11), (20, 29), (20, 51), (20, 71), (20, 91)):
            a, b = v.gradient(d, w)
            self.assertEqual(d * a + w * b, 5 * v.vol(4, d, w))
            h = F(1, 100)
            for axis, target in ((0, a), (1, b)):

                def f(t, axis=axis, d=d, w=w):
                    return v.vol(
                        4, d + (t if axis == 0 else 0), w + (t if axis == 1 else 0)
                    )

                derivative = (
                    -f(-3 * h)
                    + 9 * f(-2 * h)
                    - 45 * f(-h)
                    + 45 * f(h)
                    - 9 * f(2 * h)
                    + f(3 * h)
                ) / (60 * h)
                self.assertEqual(target, derivative)
        for j in range(1, 6):
            self.assertEqual(v.vol(j, 7, 7 * j), 7 ** (j + 1))

    def test_envelope_r_endpoint_reduction(self):
        for cap, W, l in ((12, 15, 4), (20, 25, 7), (40, 51, 9)):
            V, T = 2 * cap // l, 2 * W // l
            bw = bd = F(0)
            for d in range(1, V + 1):
                for w in range(4, min(T, 4 * d) + 1):
                    a, b = v.gradient(d, w)
                    values = [V * a + T * b, (d - 1) * a + (w - 4) * b]
                    for r in range((l + 1) // 2, min(l - 1, cap // d, W // w) + 1):
                        scale = min(F(1), F(2, l - r))
                        values.append(
                            (d - 1 + scale * (cap - r * d)) * a
                            + (w - 4 + scale * (W - r * w)) * b
                        )
                    e = max(values) / 5
                    bw = max(bw, e / w)
                    bd = max(bd, e / d)
            self.assertEqual(v.proper_bound(cap, W, l)[0], min(T * bw, V * bd))

    def test_counts_losses_and_shift(self):
        for m, W, cap, last in ((4, 8, 4, 2), (5, 10, 5, 2), (7, 12, 6, 3)):
            b = v.ci.fi.hm.tq.Board(m, W, cap, last)
            xs = [
                (sum(x), sum(i * x[i] for i in range(5)), x[4])
                for x in itertools.product(range(cap + 1), repeat=5)
                if sum(x) <= cap
            ]
            self.assertEqual(
                b.count(cap, W, last),
                sum(t <= cap and u <= W and c <= last for t, u, c in xs),
            )
            for A, D, gap, shift in ((9, 4, 5, 0), (9, 4, 5, W), (11, 5, 3, W)):
                for d, w, q in ((1, 4, 1), (2, 5, 1), (2, 8, 2)):
                    direct = 0
                    for i in range(1, last + 1):
                        for t, u, c in xs:
                            if (
                                t + i * d <= cap
                                and u + i * w <= W
                                and c + i * q <= last
                            ):
                                L = m * A + shift - i * (D * d + gap) - D * t
                                direct += max(0, L + gap) - max(0, L)
                    self.assertEqual(
                        direct, v.ci.fi.hm.loss(b, A, D, d, w, q, gap, shift=shift)
                    )

    def test_inflated_direction_counterexample(self):
        def C(a, b):
            return sum(
                x + y <= a and y <= b for x in range(a + 1) for y in range(a + 1)
            )

        self.assertEqual(C(10, 10) - 2 * C(9, 8) + C(8, 6), 0)
        # Actual ideal (x,y) leaves one point, so inflated directions cannot be used here.
        self.assertEqual(C(10, 10) - C(9, 10) - C(9, 9) + C(8, 9), 1)


if __name__ == "__main__":
    unittest.main(verbosity=2)
