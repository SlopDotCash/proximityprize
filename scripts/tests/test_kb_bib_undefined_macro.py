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


class UndefinedMacroTests(unittest.TestCase):
    def test_undefined_bare_macro_is_rejected(self):
        with self.assertRaisesRegex(ValueError, "Undefined BibTeX @string macro: jmlr"):
            load("@misc{ok, journal = jmlr}\n")

    def test_macro_defined_after_use_is_rejected(self):
        with self.assertRaisesRegex(ValueError, "Undefined BibTeX @string macro: j"):
            load("@misc{ok, journal = j}\n@string{j = {JMLR}}\n")

    def test_numbers_months_and_defined_macros_still_load(self):
        entries = load(
            "@string{j = {JMLR}}\n"
            "@misc{ok, journal = j, month = oct, year = 2020, volume = 4}\n"
        )
        self.assertEqual(entries[0].fields["journal"], "JMLR")
        self.assertEqual(entries[0].fields["year"], "2020")


if __name__ == "__main__":
    unittest.main()
