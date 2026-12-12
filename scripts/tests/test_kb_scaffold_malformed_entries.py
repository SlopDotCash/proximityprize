"""Tests for malformed references.json in scaffold_paper."""
import sys
import tempfile
import unittest
from pathlib import Path

SCRIPTS_DIR = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(SCRIPTS_DIR / "kb"))
import scaffold_paper


def load(payload_text):
    with tempfile.TemporaryDirectory() as tmp:
        references = Path(tmp) / "references.json"
        references.write_text(payload_text, encoding="utf-8")
        return scaffold_paper.load_entries(references, Path(tmp) / "refs.bib")


class ScaffoldMalformedEntriesTests(unittest.TestCase):
    def test_entries_list_is_rejected_clearly(self):
        with self.assertRaisesRegex(ValueError, "entries"):
            load('{"entries": ["K"]}')

    def test_top_level_list_is_rejected_clearly(self):
        with self.assertRaisesRegex(ValueError, "entries"):
            load('["K"]')

    def test_non_object_entry_is_rejected_clearly(self):
        with self.assertRaisesRegex(ValueError, "entries"):
            load('{"entries": {"K": "not-an-object"}}')

    def test_well_formed_entries_still_load(self):
        entries = load('{"entries": {"K": {"title": "T"}}}')
        self.assertEqual(entries, {"K": {"title": "T"}})


if __name__ == "__main__":
    unittest.main()
