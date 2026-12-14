import sys
import tempfile
import unittest
from pathlib import Path

SCRIPTS_DIR = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(SCRIPTS_DIR / "kb"))
import extract_lean_citations
import review_context


class DuplicateJsonKeyTests(unittest.TestCase):
    def write(self, tmp, text):
        path = Path(tmp) / "references.json"
        path.write_text(text, encoding="utf-8")
        return path

    def test_review_context_refuses_duplicate_entry_key(self):
        with tempfile.TemporaryDirectory() as tmp:
            path = self.write(
                tmp,
                '{"entries": {"Smith2020": {"title": "A"},'
                ' "Smith2020": {"title": "B"}}}')
            with self.assertRaisesRegex(ValueError, "duplicate key 'Smith2020'"):
                review_context.load_json(path)

    def test_citations_refuses_duplicate_entries_key(self):
        with tempfile.TemporaryDirectory() as tmp:
            path = self.write(
                tmp,
                '{"entries": {"Smith2020": {}},'
                ' "entries": {"Jones2021": {}}}')
            with self.assertRaisesRegex(ValueError, "duplicate key 'entries'"):
                extract_lean_citations.load_reference_keys(
                    path, Path(tmp) / "references.bib")

    def test_unique_keys_still_load(self):
        with tempfile.TemporaryDirectory() as tmp:
            path = self.write(
                tmp, '{"entries": {"Smith2020": {}, "Jones2021": {}}}')
            self.assertEqual(
                sorted(review_context.load_json(path)["entries"]),
                ["Jones2021", "Smith2020"])
            self.assertEqual(
                extract_lean_citations.load_reference_keys(
                    path, Path(tmp) / "references.bib"),
                ["Jones2021", "Smith2020"])


if __name__ == "__main__":
    unittest.main()
