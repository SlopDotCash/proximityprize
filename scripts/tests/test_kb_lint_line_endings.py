"""Tests for KB paper frontmatter with non-LF line endings."""
import sys
import unittest
from pathlib import Path

SCRIPTS_DIR = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(SCRIPTS_DIR / "kb"))
import lint


class FrontmatterLineEndingTests(unittest.TestCase):
    def test_crlf_frontmatter_is_parsed(self):
        fields = lint.parse_frontmatter(
            "---\r\n"
            "bibkey: ABF26\r\n"
            "canonical_url: https://example.org/paper\r\n"
            "---\r\n"
            "body\r\n"
        )
        self.assertEqual(fields["bibkey"], "ABF26")
        self.assertEqual(fields["canonical_url"], "https://example.org/paper")

    def test_cr_frontmatter_is_parsed(self):
        fields = lint.parse_frontmatter("---\rbibkey: ABF26\r---\rbody\r")
        self.assertEqual(fields, {"bibkey": "ABF26"})


if __name__ == "__main__":
    unittest.main()
