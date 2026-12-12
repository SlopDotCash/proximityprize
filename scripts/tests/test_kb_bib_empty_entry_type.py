"""Regression tests: a BibTeX entry with no (or numeric) type is rejected."""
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


class EmptyEntryTypeTests(unittest.TestCase):
    def test_empty_type_rejected(self):
        with self.assertRaises(ValueError):
            load("@{k, title = {A}}\n")

    def test_numeric_type_rejected(self):
        with self.assertRaises(ValueError):
            load("@123{k, title = {A}}\n")

    def test_normal_entry_still_loads(self):
        entries = load("@misc{k, title = {A}}\n")
        self.assertEqual([(e.key, e.entry_type) for e in entries], [("k", "misc")])


if __name__ == "__main__":
    unittest.main()
