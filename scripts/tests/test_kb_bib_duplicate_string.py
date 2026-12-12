import sys
import tempfile
import unittest
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "kb"))
from common import load_bib_entries  # noqa: E402


def load(text):
    with tempfile.TemporaryDirectory() as tmp:
        path = Path(tmp) / "references.bib"
        path.write_text(text, encoding="utf-8")
        return load_bib_entries(path)


class DuplicateStringMacroTests(unittest.TestCase):
    def test_redefined_macro_is_rejected(self):
        with self.assertRaisesRegex(ValueError, "Duplicate BibTeX @string macro.*j"):
            load("@string{j = {First}}\n@string{j = {Second}}\n"
                 "@misc{ok, journal = j}\n")

    def test_macro_names_are_case_insensitive(self):
        with self.assertRaisesRegex(ValueError, "Duplicate BibTeX @string macro"):
            load("@string{JACM = {First}}\n@string{jacm = {Second}}\n")

    def test_distinct_macros_still_expand(self):
        entries = load("@string{a = {Alpha}}\n@string{b = {Beta}}\n"
                       "@misc{ok, journal = a, series = b}\n")
        self.assertEqual(entries[0].fields["journal"], "Alpha")
        self.assertEqual(entries[0].fields["series"], "Beta")


if __name__ == "__main__":
    unittest.main()
