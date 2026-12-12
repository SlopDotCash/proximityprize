"""Regression: a quoted YAML key is the same field as the plain key."""
import sys
import unittest
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "kb"))
import lint


class QuotedKeyTests(unittest.TestCase):
    def test_double_quoted_frontmatter_key(self):
        fields = lint.parse_frontmatter('---\n"bibkey": Smith2020\n---\n')
        self.assertEqual(fields.get("bibkey"), "Smith2020")

    def test_single_quoted_metadata_key(self):
        fields = lint.parse_metadata_fields(["'bibkey': Smith2020"])
        self.assertEqual(fields.get("bibkey"), "Smith2020")

    def test_quoted_key_containing_colon_space(self):
        fields = lint.parse_frontmatter('---\n"a: b": v\nbibkey: K\n---\n')
        self.assertEqual(fields, {"a: b": "v", "bibkey": "K"})

    def test_quoted_and_plain_duplicate_key_reported(self):
        errors = []
        lint.parse_frontmatter('---\n"bibkey": A\nbibkey: B\n---\n', errors)
        self.assertEqual(len(errors), 1, errors)

    def test_plain_keys_unchanged(self):
        self.assertEqual(lint.parse_metadata_fields(["bibkey: K"]), {"bibkey": "K"})


if __name__ == "__main__":
    unittest.main()
