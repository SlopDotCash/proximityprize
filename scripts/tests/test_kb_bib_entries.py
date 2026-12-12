"""Tests for the knowledge-base BibTeX entry parser."""
import sys
import tempfile
import unittest
from pathlib import Path

SCRIPTS_DIR = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(SCRIPTS_DIR / "kb"))
from common import load_bib_entries


def parse(text: str):
    with tempfile.NamedTemporaryFile(
        "w", suffix=".bib", delete=False, encoding="utf-8"
    ) as handle:
        handle.write(text)
        path = Path(handle.name)
    try:
        return load_bib_entries(path)
    finally:
        path.unlink()


class BibEntryTests(unittest.TestCase):
    def test_entry_without_fields_does_not_swallow_the_next_entry(self):
        entries = parse(
            "@misc{lonely}\n"
            "@article{real, title={T}, author={A}, year={2020}}\n"
        )
        self.assertEqual([entry.key for entry in entries], ["lonely", "real"])
        self.assertEqual(entries[0].fields, {})
        self.assertEqual(entries[1].fields["title"], "T")

    def test_entry_without_fields_at_end_of_file_is_kept(self):
        entries = parse("@misc{lonely}\n")
        self.assertEqual([entry.key for entry in entries], ["lonely"])
        self.assertEqual(entries[0].fields, {})

    def test_entry_with_trailing_comma_still_parses(self):
        entries = parse("@misc{trailing,}\n")
        self.assertEqual([entry.key for entry in entries], ["trailing"])
        self.assertEqual(entries[0].fields, {})


if __name__ == "__main__":
    unittest.main()
