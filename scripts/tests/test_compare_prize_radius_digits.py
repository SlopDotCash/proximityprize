"""A radius with huge terms is refused before exact exponentiation.

``parse_claim`` accepted 80-digit radius terms, and ``score_holds``
raises ``denominator - numerator`` to the 12800th power: a candidate
tree could make the spot check compute million-digit integers. The
tracks have ``n <= 2**21`` and submitted denominators reach
268435456, so twelve digits per term is ample headroom.
"""
import sys
import unittest
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "integration"))
from compare_prize import parse_claim


class RadiusTermDigitTests(unittest.TestCase):
    def test_huge_radius_terms_are_refused(self):
        # A third, spelled with thirteen-digit terms: admissible as a
        # ratio and comfortably inside the score, so only the digit
        # bound refuses it.
        with self.assertRaisesRegex(ValueError, "invalid radius"):
            parse_claim("7000", "1000000000001/3000000000003", 2**18, True)

    def test_submitted_radius_still_parses(self):
        result = parse_claim("7011", "2417/7651", 2**18, True)
        self.assertEqual(result["agreements"], 179332)
        result = parse_claim("6450", "79136168/268435456", 2**21, True)
        self.assertEqual(result["agreements"], 1478901)


if __name__ == "__main__":
    unittest.main()
