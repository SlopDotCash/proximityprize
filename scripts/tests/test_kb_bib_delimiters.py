"""BibTeX entry delimiters: parentheses and fieldless entries."""
import sys
import tempfile
import unittest
from pathlib import Path

SCRIPTS_DIR = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(SCRIPTS_DIR / "kb"))
import common


class BibDelimiterTests(unittest.TestCase):
    def load(self, text):
        with tempfile.TemporaryDirectory() as directory:
            path = Path(directory) / "references.bib"
            path.write_text(text, encoding="utf-8")
            return common.load_bib_entries(path)

    def test_parenthesized_entry_is_not_dropped(self):
        entries = self.load(
            "@article(key1, title = {Real (Title)}, year = {2026})\n"
            "@book{key2, title = {Two}, year = {2025}}\n"
        )
        self.assertEqual([entry.key for entry in entries], ["key1", "key2"])
        self.assertEqual(entries[0].fields["title"], "Real (Title)")
        self.assertEqual(entries[0].fields["year"], "2026")

    def test_fieldless_entry_does_not_swallow_the_next_entry(self):
        entries = self.load(
            "@misc{key1}\n"
            "@misc(key2)\n"
            "@article{key3, title = {Three}}\n"
        )
        self.assertEqual([entry.key for entry in entries], ["key1", "key2", "key3"])
        self.assertEqual(entries[2].fields["title"], "Three")


if __name__ == "__main__":
    unittest.main()
