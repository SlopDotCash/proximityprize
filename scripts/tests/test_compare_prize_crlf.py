"""CRLF metadata files name the same score and claim as LF ones.

``score.txt`` / ``radius.txt`` / ``unsafe-index.txt`` committed with
CRLF line endings (a Windows checkout of the companion repo) were
rejected as an invalid score/claim: ``parse_claim`` stripped only
the trailing ``\n``, leaving the ``\r`` for the digit check.
"""
import sys
import unittest
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "integration"))
from compare_prize import parse_claim


class ComparePrizeCrlfTests(unittest.TestCase):
    def test_crlf_lower_claim(self):
        result = parse_claim("12799\r\n", "1/2\r\n", 256, True)
        self.assertEqual(result["centibits"], 12799)
        self.assertEqual(result["claim"], "1/2")
        self.assertEqual(result["next_agreements"], 128)

    def test_crlf_upper_claim(self):
        result = parse_claim("1\r\n", "1\r\n", 2**21, False)
        self.assertIsNone(result["next_max_unsafe_index"])

    def test_lf_and_bare_still_parse(self):
        self.assertEqual(
            parse_claim("12799\n", "1/2\n", 256, True)["next_agreements"],
            128)
        self.assertEqual(
            parse_claim("12799", "1/2", 256, True)["next_agreements"], 128)

    def test_extra_lines_still_rejected(self):
        for score, claim in [("12799\r\n\r\n", "1/2\r\n"),
                             ("12799\r\n", "1/2\r\n1/2\r\n")]:
            with self.assertRaises(ValueError):
                parse_claim(score, claim, 256, True)


if __name__ == "__main__":
    unittest.main()
