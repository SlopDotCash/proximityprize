"""Regression tests: frontmatter delimiters with trailing whitespace."""
import sys
import unittest
from pathlib import Path

SCRIPTS_DIR = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(SCRIPTS_DIR / "kb"))
import lint


class FrontmatterTrailingSpaceTests(unittest.TestCase):
    def test_opening_and_closing_delimiters_with_trailing_space(self):
        fields = lint.parse_frontmatter("--- \nbibkey: K\ntitle: T\n--- \nbody\n")
        self.assertEqual(fields.get("bibkey"), "K")
        self.assertEqual(fields.get("title"), "T")

    def test_closing_delimiter_with_trailing_tab_at_eof(self):
        fields = lint.parse_frontmatter("---\nbibkey: K\n---\t")
        self.assertEqual(fields.get("bibkey"), "K")

    def test_plain_delimiters_still_work(self):
        fields = lint.parse_frontmatter("---\nbibkey: K\n---\nbody\n")
        self.assertEqual(fields.get("bibkey"), "K")

    def test_four_dashes_is_not_a_delimiter(self):
        self.assertEqual(lint.parse_frontmatter("----\nbibkey: K\n----\n"), {})


if __name__ == "__main__":
    unittest.main()
