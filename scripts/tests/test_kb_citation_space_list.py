"""Space-separated citation lists must count every leading key."""
import sys
import unittest
from pathlib import Path

SCRIPTS_DIR = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(SCRIPTS_DIR / "kb"))
import extract_lean_citations as citations


class CitationSpaceListTests(unittest.TestCase):
    KEYS = {"Smith2020", "Jones2021", "Brown2022"}

    def test_space_pair_counts_both_keys(self):
        self.assertEqual(
            citations.extract_bracket_keys("[Smith2020 Jones2021]", self.KEYS),
            {"Smith2020", "Jones2021"})

    def test_space_list_before_locator_counts_all_keys(self):
        self.assertEqual(
            citations.extract_bracket_keys(
                "[Smith2020 Jones2021 Brown2022 Thm 1.1]", self.KEYS),
            {"Smith2020", "Jones2021", "Brown2022"})

    def test_locator_words_are_not_citations(self):
        self.assertEqual(
            citations.extract_bracket_keys("[Smith2020 Thm 1.1]", self.KEYS),
            {"Smith2020"})
        self.assertEqual(
            citations.extract_bracket_keys("[see Smith2020]", self.KEYS),
            set())


if __name__ == "__main__":
    unittest.main()
