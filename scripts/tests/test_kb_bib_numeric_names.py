"""Tests for numeric BibTeX field and entry-type names."""
import sys
import tempfile
import unittest
from pathlib import Path

SCRIPTS_DIR = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(SCRIPTS_DIR / "kb"))
import common


def load(text):
    with tempfile.TemporaryDirectory() as tmp:
        path = Path(tmp) / "refs.bib"
        path.write_text(text, encoding="utf-8")
        return common.load_bib_entries(path)


class BibNumericNameTests(unittest.TestCase):
    def test_numeric_field_name_is_rejected(self):
        with self.assertRaisesRegex(ValueError, "field name"):
            load("@article{K, 123 = {x}, title={T}}\n")

    def test_numeric_entry_type_is_rejected(self):
        with self.assertRaisesRegex(ValueError, "entry type"):
            load("@123{K, title={T}}\n")

    def test_ordinary_names_still_load(self):
        entries = load("@article{K, title={T}, issue_date={2020}}\n")
        self.assertEqual(entries[0].entry_type, "article")
        self.assertEqual(entries[0].fields["issue_date"], "2020")


if __name__ == "__main__":
    unittest.main()
