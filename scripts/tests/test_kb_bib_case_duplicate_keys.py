#!/usr/bin/env python3
"""BibTeX keys differing only by case are duplicates, not two entries.

Classic BibTeX matches citation keys case-insensitively and reports a
repeated entry for Smith2020/smith2020, keeping only one. The loader
compared keys exactly, so references.json catalogued both spellings as
distinct entries that no BibTeX build can tell apart.
"""
import sys
import tempfile
import unittest
from pathlib import Path

SCRIPTS_DIR = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(SCRIPTS_DIR / "kb"))
from common import load_bib_entries


def load(text):
    with tempfile.TemporaryDirectory() as tmp:
        path = Path(tmp) / "references.bib"
        path.write_text(text, encoding="utf-8")
        return load_bib_entries(path)


class CaseDuplicateBibKeyTests(unittest.TestCase):
    def test_case_variant_keys_are_rejected(self):
        with self.assertRaisesRegex(ValueError, "Duplicate BibTeX key"):
            load("@article{Smith2020, title={First}}\n"
                 "@article{smith2020, title={Second}}\n")

    def test_keys_differing_beyond_case_still_load(self):
        entries = load("@article{Smith2020, title={First}}\n"
                       "@article{Smith2021, title={Second}}\n")
        self.assertEqual([e.key for e in entries], ["Smith2020", "Smith2021"])


if __name__ == "__main__":
    unittest.main()
