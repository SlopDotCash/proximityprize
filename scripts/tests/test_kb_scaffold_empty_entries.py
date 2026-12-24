"""Tests for empty / deeply nested references.json in scaffold_paper.

``load_entries`` accepted ``{"entries": {}}``: sync_from_bib refuses to
write an empty export, so an empty object is a truncated export, yet
``--all-missing`` reported success while scaffolding nothing from it.
A deeply nested export raised RecursionError from the JSON decoder,
which the ValueError handler did not catch, escaping as a traceback
instead of the named regenerate refusal.
"""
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


class ScaffoldEmptyEntriesTests(unittest.TestCase):
    def test_empty_entries_object_is_rejected(self):
        with self.assertRaisesRegex(ValueError, "entries"):
            load('{"entries": {}}')

    def test_deeply_nested_export_is_rejected_clearly(self):
        payload = '{"entries": ' + "[" * 2000 + "]" * 2000 + "}"
        with self.assertRaisesRegex(ValueError, "export"):
            load(payload)

    def test_well_formed_entries_still_load(self):
        entries = load('{"entries": {"K": {"title": "T"}}}')
        self.assertEqual(entries, {"K": {"title": "T"}})


if __name__ == "__main__":
    unittest.main()
