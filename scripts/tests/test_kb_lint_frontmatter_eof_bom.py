#!/usr/bin/env python3
"""Frontmatter closing delimiter at EOF / UTF-8 BOM must still parse."""
import sys
import unittest
from pathlib import Path

SCRIPTS_DIR = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(SCRIPTS_DIR / "kb"))
import lint


class FrontmatterEofBomTests(unittest.TestCase):
    def test_closing_delimiter_at_eof_without_newline(self):
        fields = lint.parse_frontmatter("---\nbibkey: K\nstatus: stub\n---")
        self.assertEqual(fields, {"bibkey": "K", "status": "stub"})

    def test_utf8_bom_before_opening_delimiter(self):
        fields = lint.parse_frontmatter("\ufeff---\nbibkey: K\n---\nbody\n")
        self.assertEqual(fields, {"bibkey": "K"})

    def test_bom_and_eof_delimiter_together(self):
        fields = lint.parse_frontmatter("\ufeff---\nbibkey: K\n---")
        self.assertEqual(fields, {"bibkey": "K"})

    def test_unterminated_frontmatter_still_empty(self):
        self.assertEqual(lint.parse_frontmatter("---\nbibkey: K\n"), {})
        self.assertEqual(lint.parse_frontmatter("---\nbibkey: K\n----"), {})


if __name__ == "__main__":
    unittest.main()
