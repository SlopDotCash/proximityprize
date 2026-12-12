"""Regression: YAML double-quoted escape sequences decode to their value."""
import sys
import unittest
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "kb"))
import lint


class YamlEscapeTests(unittest.TestCase):
    def test_unicode_and_hex_escapes(self):
        fields = lint.parse_frontmatter(
            '---\nbibkey: "\\u0053mith\\x32\\U00000030"\n---\n')
        self.assertEqual(fields["bibkey"], "Smith20")

    def test_simple_escapes(self):
        fields = lint.parse_frontmatter(
            '---\ncanonical_url: "https:\\/\\/example.org\\/a\\tb"\n---\n')
        self.assertEqual(fields["canonical_url"], "https://example.org/a\tb")

    def test_scaffolded_non_ascii_title_round_trips(self):
        # scaffold_paper.yaml_quote is json.dumps, which emits \uXXXX.
        fields = lint.parse_metadata_fields(['notes: "caf\\u00e9"'])
        self.assertEqual(fields["notes"], "café")

    def test_unknown_escape_kept_literal(self):
        fields = lint.parse_frontmatter('---\ntitle: "a\\qb"\n---\n')
        self.assertEqual(fields["title"], "a\\qb")

    def test_single_quoted_unchanged(self):
        fields = lint.parse_frontmatter("---\ntitle: 'a\\nb'\n---\n")
        self.assertEqual(fields["title"], "a\\nb")


if __name__ == "__main__":
    unittest.main()
