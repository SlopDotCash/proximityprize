"""BOM-prefixed metadata files name the same score and claim as plain ones."""
import sys
import unittest
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "integration"))
from compare_prize import parse_claim

BOM = "\ufeff"


class ComparePrizeBomTests(unittest.TestCase):
    def test_bom_lower_claim(self):
        result = parse_claim(BOM + "12799\n", BOM + "1/2\n", 256, True)
        self.assertEqual(result["centibits"], 12799)
        self.assertEqual(result["claim"], "1/2")
        self.assertEqual(result["next_agreements"], 128)

    def test_bom_upper_claim(self):
        result = parse_claim(BOM + "1\n", BOM + "1\n", 2**21, False)
        self.assertIsNone(result["next_max_unsafe_index"])

    def test_double_or_inner_bom_still_rejected(self):
        for score, claim in [(BOM + BOM + "12799\n", "1/2\n"),
                             ("12799\n", "1/" + BOM + "2\n"),
                             (BOM + "\n", "1/2\n")]:
            with self.assertRaises(ValueError):
                parse_claim(score, claim, 256, True)


if __name__ == "__main__":
    unittest.main()
