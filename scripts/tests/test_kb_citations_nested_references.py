"""A deeply nested references.json must be a named refusal, not a traceback.

`json.loads` raises `RecursionError` (not a `ValueError`) on a deeply
nested document, so it escaped both `load_reference_keys` and main's
named-refusal handler. A plain syntax error likewise reached the user
without naming the malformed file.
"""
import sys
import tempfile
import unittest
from pathlib import Path

SCRIPTS_DIR = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(SCRIPTS_DIR / "kb"))
import extract_lean_citations as citations


class NestedReferencesTests(unittest.TestCase):
    def load(self, text):
        with tempfile.TemporaryDirectory() as tmp:
            references = Path(tmp) / "references.json"
            references.write_text(text, encoding="utf-8")
            return citations.load_reference_keys(
                references, Path(tmp) / "refs.bib")

    def test_deeply_nested_references_is_a_named_value_error(self):
        nested = "[" * 10000 + "]" * 10000
        with self.assertRaises(ValueError) as caught:
            self.load(nested)
        self.assertIn("references.json", str(caught.exception))
        self.assertIn("sync_from_bib.py", str(caught.exception))

    def test_malformed_references_names_the_file(self):
        with self.assertRaises(ValueError) as caught:
            self.load("{not json")
        self.assertIn("references.json", str(caught.exception))

    def test_valid_references_still_load(self):
        self.assertEqual(
            self.load('{"entries": {"Smith2020": {}, "Jones2021": {}}}'),
            ["Jones2021", "Smith2020"],
        )


if __name__ == "__main__":
    unittest.main()
