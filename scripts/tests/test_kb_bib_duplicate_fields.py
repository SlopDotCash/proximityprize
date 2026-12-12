import sys
import unittest
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "kb"))

import common


class DuplicateBibFieldsTest(unittest.TestCase):
    def test_duplicate_title_is_rejected(self):
        with self.assertRaises(ValueError):
            common.parse_bib_fields("title = {A}, title = {B}")

    def test_duplicate_title_any_casing_is_rejected(self):
        with self.assertRaises(ValueError):
            common.parse_bib_fields("Title = {A}, TITLE = {B}")

    def test_distinct_fields_are_unchanged(self):
        self.assertEqual(
            common.parse_bib_fields("title = {A}, year = {2026}"),
            {"title": "A", "year": "2026"},
        )


if __name__ == "__main__":
    unittest.main()
