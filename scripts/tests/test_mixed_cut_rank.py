"""Cross-check the mixed-cut rank calculation against its independent paths."""

from pathlib import Path
import sys
import unittest

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "probes"))
import probe_mixed_cut_rank as rank


class MixedCutRank(unittest.TestCase):
    def test_original_comparison(self):
        for seed, expected in [(22, 175369318505947579922841130463055561367),
                               (23, 129189667602752608204275745688943347416)]:
            floor = rank.closure(67, 68, 8, 12, [(5, 5, seed)])
            self.assertEqual(rank.contraction(floor, 8), expected)
            self.assertEqual(rank.paths(67, 8, *rank.differences(floor)), expected)

    def test_signed_certificates(self):
        source = rank.LEAN.read_text(encoding="utf-8")
        for name, p, q, extra, lo, hi in rank.PROFILES:
            cert = rank.certificate(source, name)
            for r in (lo, hi):
                floor = rank.closure(r, 135 - r, p, q, [(5, 5, 21), *extra])
                self.assertEqual((p, *rank.differences(floor)), cert)
                self.assertEqual(rank.paths(r, *cert), rank.contraction(floor, p))
                self.assertLess(rank.paths(r, *cert), rank.BUDGET)

    def test_tightest_case(self):
        floor = rank.closure(67, 68, 9, 18, [(5, 5, 21), (4, 5, 19)])
        self.assertEqual(rank.contraction(floor, 9), 154014506059691404213426263423545417142)

    def test_degenerate_pencil_edge(self):
        floor = rank.closure(55, 80, 8, 14, [(5, 5, 21)])
        floor[2][9] += 1
        with self.assertRaisesRegex(ValueError, "pencil"):
            rank.contraction(floor, 8)
        with self.assertRaises(ValueError):
            rank.closure(55, 80, 8, 14, [(5, 5, 26)])

    def test_unmarked_controls(self):
        self.assertEqual(rank.control(False), 16)
        self.assertEqual(rank.control(True), 25)


if __name__ == "__main__":
    unittest.main()
