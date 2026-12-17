"""Regression tests: a dangling BibTeX `#` concatenation is rejected."""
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


class DanglingConcatTests(unittest.TestCase):
    def test_dangling_hash_at_entry_end_rejected(self):
        with self.assertRaises(ValueError):
            load("@misc{k, title = {C} #}\n")

    def test_dangling_hash_before_newline_rejected(self):
        with self.assertRaises(ValueError):
            load("@misc{k, title = {C} #\n}\n")

    def test_real_concatenation_still_works(self):
        entries = load("@misc{k, title = {C} # {D}}\n")
        self.assertEqual(entries[0].fields["title"], "CD")


if __name__ == "__main__":
    unittest.main()
