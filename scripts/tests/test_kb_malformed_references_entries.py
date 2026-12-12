"""Malformed generated indexes must fail, not degrade into wrong key sets.

``entries`` as a string made the loaders iterate it character by
character (keys ``a``/``b``/``c`` for ``"abc"``), and a missing
``entries`` object silently produced an empty key set, so
extract_lean_citations would write an empty citation map over the good
one and lint would report every paper page as keyless.
"""
import json
import sys
import tempfile
import unittest
from pathlib import Path

SCRIPTS_DIR = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(SCRIPTS_DIR / "kb"))
import extract_lean_citations
import lint


class MalformedReferencesEntriesTests(unittest.TestCase):
    def write(self, directory, name, payload):
        path = Path(directory) / name
        path.write_text(json.dumps(payload), encoding="utf-8")
        return path

    def test_string_entries_rejected_by_both_loaders(self):
        with tempfile.TemporaryDirectory() as tmp:
            refs = self.write(tmp, "references.json", {"entries": "abc"})
            with self.assertRaisesRegex(ValueError, "missing an `entries` object"):
                extract_lean_citations.load_reference_keys(refs, Path(tmp) / "x.bib")
            with self.assertRaisesRegex(ValueError, "missing an `entries` object"):
                lint.load_reference_keys(refs, Path(tmp) / "x.bib")

    def test_missing_entries_rejected_instead_of_empty_keys(self):
        with tempfile.TemporaryDirectory() as tmp:
            refs = self.write(tmp, "references.json", {"count": 3})
            with self.assertRaisesRegex(ValueError, "missing an `entries` object"):
                extract_lean_citations.load_reference_keys(refs, Path(tmp) / "x.bib")

    def test_string_cited_keys_rejected(self):
        with tempfile.TemporaryDirectory() as tmp:
            cites = self.write(tmp, "lean-citations.json", {"keys": "abc"})
            with self.assertRaisesRegex(ValueError, "missing a `keys` object"):
                lint.load_cited_keys(cites)

    def test_well_formed_indexes_still_load(self):
        with tempfile.TemporaryDirectory() as tmp:
            refs = self.write(tmp, "references.json",
                              {"entries": {"B2020": {}, "A2020": {}}})
            self.assertEqual(
                extract_lean_citations.load_reference_keys(refs, Path(tmp) / "x.bib"),
                ["A2020", "B2020"])
            self.assertEqual(lint.load_reference_keys(refs, Path(tmp) / "x.bib"),
                             {"A2020", "B2020"})
            cites = self.write(tmp, "lean-citations.json", {"keys": {"A2020": []}})
            self.assertEqual(lint.load_cited_keys(cites), {"A2020"})


if __name__ == "__main__":
    unittest.main()
