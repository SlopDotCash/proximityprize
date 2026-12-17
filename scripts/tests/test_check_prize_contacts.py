"""Independent checks for the local arithmetic in check_prize_contacts."""

import sys
import unittest
from itertools import product
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "integration"))
from check_prize_contacts import (
    bit_obstruction, check_grids, decoder_outputs, frobenius, grid_margins,
    mul, ranks, sphere_margin, square, tables, top_coefficient,
)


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

    def test_bit_support_and_coefficient(self):
        self.assertEqual(bit_obstruction(), 6)
        # Only indices 4, 5 and 6 can contribute at degree 112.
        top = [0]*4 + [10182419844843396460, 17961042017278059423, 17727181491632236913, 1]
        base = [0]*4 + [6499741950313146293, 3163616784797158899, 8108592117424070881]
        low = [0]*4 + [6318006798845402184, 9920348466408400594, 12386826283731707369]
        high = base + frobenius(top, 7)[7:]
        self.assertEqual(top_coefficient(base, top, low, high), 1021429033484112475)
        with self.assertRaisesRegex(ValueError, "zero coefficient"):
            top_coefficient(base, top, base, high)
        with self.assertRaisesRegex(ValueError, "decomposition"):
            top_coefficient(base, top, low, high[:-1])

    def test_frobenius_decoder(self):
        vec7 = [1023422884874218265, 9407229660284169416, 7806951999081927768, 2382128017496103213]
        high = [0]*5 + [1556635814323292854, 14975067897373785197,
                        14708047315811519506, 42203700401925416]
        low = [0]*3 + [6599959795977431681, 6318006798845402184, 9920348466408400594,
                       12386826283731707369, 2627256842609167987, 16505615542411941983]
        self.assertEqual(decoder_outputs(vec7, 5, high, low), [1, 0, 0, 0])
        low[3] ^= 1
        self.assertEqual(decoder_outputs(vec7, 5, high, low), [1, 0, 0, vec7[0]])

    def test_grid_boundaries(self):
        # Eight disjoint two-point intervals exactly partition [0, 15].
        def margins(gaps=(8, 4, 2), cost=1, height=15, r=1):
            return grid_margins((1, 1, 1, 1, r), gaps, (0, 0, 0), cost, height, 2)

        self.assertEqual(margins(), (1, 12))
        with self.assertRaisesRegex(ValueError, "overlapping"):
            margins(gaps=(8, 4, 1))
        for r in (0, 3):
            with self.assertRaisesRegex(ValueError, "multiplicity"):
                margins(r=r)
        with self.assertRaisesRegex(ValueError, "nonpositive"):
            margins(height=14)
        with self.assertRaisesRegex(ValueError, "nonpositive"):
            margins(cost=7)

    def test_grid_schedule(self):
        # Compact fixture of the grid parameters in JGrid52 source order.
        rows = [
            "7 63 0 127 137", "1 1 5 31 5", "1 1 1 255 6", "1 2 0 255 5",
            "7 63 0 127 106", "1 0 2 63 2", "1 0 1 255 3", "1 1 0 210 3",
            "2 15 0 255 42", "1 7 0 511 15", "2 3 1 31 20", "7 3 0 1023 31",
            "3 3 0 1023 15", "1 7 0 511 15", "7 1 0 2047 15", "1 1 3 63 9",
            "2 1 1 511 11", "1 7 0 511 15", "2 3 0 1023 11", "1 7 0 511 15",
            "1 0 4 63 5", "3 0 1 511 7", "1 7 0 511 15", "2 3 0 1023 11",
        ]
        text = "\n".join(f"apply grid u v w {row} _" for row in rows)
        self.assertEqual(check_grids(text), {
            "grids": 24, "grid_cases": 75747, "small_squares": 7,
            "min_degree_margin": 69, "min_count_margin": 1,
        })
        with self.assertRaisesRegex(ValueError, "overlapping"):
            check_grids(text.replace("7 63 0 127 137", "7 63 0 128 137"))


if __name__ == "__main__":
    unittest.main()
