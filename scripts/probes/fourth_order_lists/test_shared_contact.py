"""Direct small controls for quotient losses and the first-failed threshold."""

import unittest
from itertools import product

if __package__:
    from . import shared_contact as sc
else:
    import shared_contact as sc


class SharedContact(unittest.TestCase):
    def test_widths(self):
        samples = 0
        for m, W, v, c in [(5, 8, 2, 1), (7, 11, 5, 2), (9, 14, 7, 3)]:
            board = sc.mp.tq.Board(m, W, v, c)
            jets = [
                (sum(x), sum(i * a for i, a in enumerate(x)), x[-1])
                for x in product(range(v + 1), repeat=5)
                if sum(x) <= v
            ]
            for D, A, gap in [(7, 8, 1), (4, 9, 5), (2, 9, 7), (2, 9, 4), (5, 11, 3)]:
                for d, w, q in [(1, 4, 1), (2, 5, 1), (2, 8, 2), (3, 7, 1)]:
                    prev = None
                    for excess in (0, 1, 3, 10, 100):
                        direct = 0
                        for i in range(1, c + 1):
                            for degree, weight, last in jets:
                                if (
                                    degree + i * d <= v
                                    and weight + i * w <= W
                                    and last + i * q <= c
                                ):
                                    width = (
                                        m * A
                                        + W
                                        - i * (D * d + gap + excess)
                                        - D * degree
                                    )
                                    direct += max(0, width + gap) - max(0, width)
                        computed = sc.ci.fi.hm.loss(
                            board, A, D, d, w, q, gap, shift=W, degree_excess=excess
                        )
                        self.assertEqual(direct, computed)
                        if prev is not None:
                            self.assertLessEqual(computed, prev)
                        prev = computed
                        samples += 1
        self.assertEqual(samples, 300)

    def test_thresholds(self):
        # Maximal admissible s and minimal admissible Delta for given b,h
        # suffice after subtracting Delta from both contact inequalities.
        for D in range(4, 12):
            for A in range(D + 1, 16):
                gamma = A - D + 4
                for b in range(A + 1):
                    for h in range(b + 1):
                        delta = D - 4 + 4 * b + 5 * h
                        s = min(delta - D + 4 + b, delta - 2 * D + 8 + A + h)
                        for u in range(1, gamma):
                            if s > delta + gamma - u:
                                self.assertGreaterEqual(
                                    delta, D - 4 + 4 * (A - u) + 5 * max(0, D - 4 - u)
                                )
                                self.assertLessEqual(s, delta + gamma - u + 1)
                                break

    def test_boundary_cases(self):
        for i, (_, _, _, _, thresholds) in enumerate(sc.PROFILES):
            D = (sc.N // 2 ** (i + 1)) - 1
            rows = list(sc.cases(i, D))
            for w, steps in thresholds.items():
                sharp = [r for r in rows if r[1:3] == (w, 2) and r[3] != "frequency"]
                self.assertEqual(len(sharp), len(steps) + 1)
                self.assertEqual(
                    [r[4] for r in sharp],
                    [sc.PROFILES[i][0] - D + 4 - u for u in (0, *steps)],
                )


if __name__ == "__main__":
    unittest.main()
