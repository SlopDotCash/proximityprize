"""Ampersand-joined citation keys without spaces.

``[Smith2020 & Jones2021]`` and the slash pair ``[GW13/KSY14]`` name
both keys, but ``[Smith2020&Jones2021]`` matched neither: the segment
split requires whitespace around ``&`` and the whole token is no key.
An exact key containing ``&`` still wins.
"""
import sys
import unittest
from pathlib import Path

SCRIPTS_DIR = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(SCRIPTS_DIR / "kb"))
import extract_lean_citations as citations


class AmpersandCitationTest(unittest.TestCase):
    def test_unspaced_ampersand_pair_names_both_keys(self):
        keys = {"Smith2020", "Jones2021"}
        self.assertEqual(
            citations.extract_bracket_keys("[Smith2020&Jones2021]", keys),
            keys)
        self.assertEqual(
            citations.extract_bracket_keys("[Smith2020&Jones2021: Thm 1]", keys),
            keys)

    def test_exact_key_containing_ampersand_wins(self):
        keys = {"Smith2020", "Jones2021", "Smith2020&Jones2021"}
        self.assertEqual(
            citations.extract_bracket_keys("[Smith2020&Jones2021]", keys),
            {"Smith2020&Jones2021"})

    def test_known_key_beside_unknown_key_shaped_name(self):
        self.assertEqual(
            citations.extract_bracket_keys(
                "[Smith2020&Missing2021]", {"Smith2020"}),
            {"Smith2020"})


if __name__ == "__main__":
    unittest.main()
