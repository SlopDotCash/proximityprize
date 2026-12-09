"""Duplicate BibTeX entry keys must not silently keep only the last entry."""

from pathlib import Path
import sys
import tempfile
import unittest

KB = Path(__file__).resolve().parents[1] / "kb"
sys.path.insert(0, str(KB))

from common import load_bib_entries


def load(text):
    with tempfile.TemporaryDirectory() as tmp:
        path = Path(tmp) / "references.bib"
        path.write_text(text, encoding="utf-8")
        return load_bib_entries(path)


class DuplicateBibKeys(unittest.TestCase):
    def test_duplicate_entry_key_is_rejected(self):
        with self.assertRaisesRegex(ValueError, "duplicate BibTeX entry key: same"):
            load("@article{same, title={First}, year={2020}}\n@book{same, title={Second}, year={2021}}\n")

    def test_distinct_keys_still_load(self):
        entries = load("@article{one, title={First}, year={2020}}\n@book{two, title={Second}, year={2021}}\n")
        self.assertEqual([e.key for e in entries], ["one", "two"])


if __name__ == "__main__":
    unittest.main()
