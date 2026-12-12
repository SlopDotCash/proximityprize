import sys
import unittest
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "kb"))
from extract_lean_citations import extract_bracket_keys

KEYS = {"Smith2020", "Jones2021"}


class ColonAndCitationTests(unittest.TestCase):
    def test_colon_locator_counted(self):
        self.assertEqual(
            extract_bracket_keys("[Smith2020: Thm 1.1]", KEYS), {"Smith2020"})

    def test_and_joined_keys_counted(self):
        self.assertEqual(
            extract_bracket_keys("[Smith2020 and Jones2021]", KEYS),
            {"Smith2020", "Jones2021"})
        self.assertEqual(
            extract_bracket_keys("[Smith2020, and Jones2021]", KEYS),
            {"Smith2020", "Jones2021"})

    def test_existing_forms_unchanged(self):
        self.assertEqual(
            extract_bracket_keys("[Smith2020, Theorem 4.7]", KEYS), {"Smith2020"})
        self.assertEqual(extract_bracket_keys("[see Smith2020]", KEYS), set())
        self.assertEqual(
            extract_bracket_keys("[Smith2020; Jones2021]", KEYS),
            {"Smith2020", "Jones2021"})


if __name__ == "__main__":
    unittest.main()
