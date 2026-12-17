"""Independent checks for the local arithmetic in check_prize_contacts."""

import sys
import unittest
from itertools import product
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "integration"))
from check_prize_contacts import mul, ranks, sphere_margin, square, tables


def direct(s, q, w, t, u):
    """Literal triLayerRank from TriNodeRank24T, counting each summand."""
    total = 0
    for a in range(min(q, t, w) + 1):
        r = min(a, w-a, u)
        for i in range(r + 1):
            loss = max(0, w - min(q, t) - r + i)
            total += max(0, s - q + w - 2*a + r - 2*i - loss)
    return total


class ContactTests(unittest.TestCase):
    def test_all_small_caps(self):
        for w, t, u in product(range(6), repeat=3):
            expected = tuple(sum(direct(s, q, w, t, u) for q in range(8)) for s in range(16))
            self.assertEqual(ranks(range(8), w, t, u, 16), expected)

    def test_truncated_tail(self):
        for w, u in product(range(5), repeat=2):
            base, tail = tables(w, u)
            for d in range(w, w+5):
                span = d + 1 - w
                expected = ranks(range(d+1), w, w, u, 512)
                self.assertEqual(tuple(base[s] + tail[s] - (tail[s-span] if s >= span else 0)
                                       for s in range(512)), expected)

    def test_quintic_bound_is_sensitive_to_the_limit(self):
        args = (434250, 342, 494000, 2274, 507990, 269755)
        self.assertGreater(sphere_margin(2**21, 951000000000000, *args), 0)
        self.assertLess(sphere_margin(2**21, 950000000000000, *args), 0)
        with self.assertRaises(ValueError):
            sphere_margin(2**21, 951000000000000, *args[:-1], 300000)

    def test_polynomial_basis(self):
        self.assertEqual(mul(1 << 63, 2), 0b11011)
        self.assertEqual(square([1, 3, 1 << 32]), [0, 1, 5, 0b11011])


if __name__ == "__main__":
    unittest.main()
