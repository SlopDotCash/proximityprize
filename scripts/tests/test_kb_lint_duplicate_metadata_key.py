"""Duplicate keys in source metadata must be reported, not last-wins.

Paper frontmatter duplicates are lint errors, but ``metadata.yml``
parsing silently kept the last value, so a duplicated ``bibkey`` whose
second spelling matched the directory name masked the mismatch the
lint exists to catch.
"""
import sys
import unittest
from pathlib import Path

SCRIPTS_DIR = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(SCRIPTS_DIR / "kb"))
import lint


class DuplicateMetadataKeyTests(unittest.TestCase):
    def test_duplicate_bibkey_is_reported(self):
        errors = []
        fields = lint.parse_metadata_fields(
            ["bibkey: Wrong2020", "bibkey: Right2020"],
            errors, "docs/kb/sources/Right2020/metadata.yml")
        self.assertEqual(fields["bibkey"], "Right2020")
        self.assertEqual(len(errors), 1)
        self.assertIn("Duplicate metadata key 'bibkey'", errors[0])

    def test_distinct_keys_report_nothing(self):
        errors = []
        fields = lint.parse_metadata_fields(
            ["bibkey: Right2020", "title: A Paper"], errors, "metadata.yml")
        self.assertEqual(fields, {"bibkey": "Right2020", "title": "A Paper"})
        self.assertEqual(errors, [])


if __name__ == "__main__":
    unittest.main()
