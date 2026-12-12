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


class MonthMacroTests(unittest.TestCase):
    def test_bare_month_abbreviation_expands(self):
        entries = load("@misc{ok, month = oct, year = {1992}}\n")
        self.assertEqual(entries[0].fields["month"], "October")

    def test_braced_month_stays_literal(self):
        entries = load("@misc{ok, month = {oct}}\n")
        self.assertEqual(entries[0].fields["month"], "oct")

    def test_user_string_overrides_month_macro(self):
        entries = load("@string{oct = {Oktober}}\n@misc{ok, month = oct}\n")
        self.assertEqual(entries[0].fields["month"], "Oktober")


if __name__ == "__main__":
    unittest.main()
