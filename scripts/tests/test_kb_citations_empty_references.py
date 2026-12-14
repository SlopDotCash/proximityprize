"""An empty bibliography export must not produce an empty citation map."""

import sys
import tempfile
import unittest
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "kb"))
from extract_lean_citations import load_reference_keys


class EmptyReferencesTests(unittest.TestCase):
    def test_empty_entries_object_is_refused(self):
        with tempfile.TemporaryDirectory() as tmp_name:
            references = Path(tmp_name) / "references.json"
            references.write_text('{"entries": {}}', encoding="utf-8")
            with self.assertRaises(ValueError):
                load_reference_keys(references, Path(tmp_name) / "missing.bib")

    def test_empty_bib_fallback_is_refused(self):
        with tempfile.TemporaryDirectory() as tmp_name:
            bib = Path(tmp_name) / "references.bib"
            bib.write_text("% no entries yet\n", encoding="utf-8")
            with self.assertRaises(ValueError):
                load_reference_keys(Path(tmp_name) / "missing.json", bib)

    def test_nonempty_entries_still_load(self):
        with tempfile.TemporaryDirectory() as tmp_name:
            references = Path(tmp_name) / "references.json"
            references.write_text(
                '{"entries": {"Smith2020": {}}}', encoding="utf-8")
            self.assertEqual(
                load_reference_keys(references, Path(tmp_name) / "missing.bib"),
                ["Smith2020"])


if __name__ == "__main__":
    unittest.main()
