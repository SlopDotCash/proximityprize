"""Tests for doubled backslashes before BibTeX braces/quotes."""
import sys
import tempfile
import unittest
from pathlib import Path

SCRIPTS_DIR = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(SCRIPTS_DIR / "kb"))
import common


def load(text):
    with tempfile.TemporaryDirectory() as tmp:
        path = Path(tmp) / "refs.bib"
        path.write_text(text, encoding="utf-8")
        return common.load_bib_entries(path)


class BibDoubleBackslashTests(unittest.TestCase):
    def test_doubled_backslash_does_not_escape_closing_brace(self):
        # `\\` is an escaped backslash, so the `}` after it closes the
        # value; treating it as escaped swallowed the rest of the entry.
        entries = load(
            r"@article{K, title={a \\}, year={2020}}" + "\n"
            r"@article{K2, title={Next}, year={2021}}" + "\n"
        )
        self.assertEqual([e.key for e in entries], ["K", "K2"])
        self.assertEqual(entries[0].fields["year"], "2020")

    def test_doubled_backslash_does_not_escape_closing_quote(self):
        entries = load(r'@article{K, title="a \\", year={2020}}' + "\n")
        self.assertEqual(entries[0].fields["year"], "2020")

    def test_single_backslash_still_escapes_brace(self):
        entries = load(r"@article{K, title={a \{ b}, year={2020}}" + "\n")
        self.assertEqual(entries[0].fields["year"], "2020")


if __name__ == "__main__":
    unittest.main()
