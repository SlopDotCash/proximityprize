import sys
import tempfile
import unittest
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "kb"))

import scaffold_paper


class ScaffoldDuplicateJsonKeysTests(unittest.TestCase):
    def load(self, text):
        with tempfile.TemporaryDirectory() as directory:
            references = Path(directory) / "references.json"
            references.write_text(text, encoding="utf-8")
            return scaffold_paper.load_entries(references, Path(directory) / "x.bib")

    def test_duplicate_bibkey_is_refused(self):
        with self.assertRaisesRegex(ValueError, "duplicate key 'Smith2020'"):
            self.load(
                '{"entries": {"Smith2020": {"title": "First"},'
                ' "Smith2020": {"title": "Second"}}}'
            )

    def test_duplicate_top_level_key_is_refused(self):
        with self.assertRaisesRegex(ValueError, "duplicate key 'entries'"):
            self.load(
                '{"entries": {"A2020": {"title": "x"}},'
                ' "entries": {"B2020": {"title": "y"}}}'
            )

    def test_unique_keys_still_load(self):
        entries = self.load('{"entries": {"Smith2020": {"title": "First"}}}')
        self.assertEqual(entries["Smith2020"]["title"], "First")


if __name__ == "__main__":
    unittest.main()
