"""Unterminated BibTeX entries must fail instead of being catalogued.

A truncated entry (EOF before the closing delimiter) was exported with
whatever fields happened to parse, and a missing close mid-file swallowed
the following entry into the first entry's body, silently dropping it
from references.json.
"""
import sys
import tempfile
import unittest
from pathlib import Path

SCRIPTS_DIR = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(SCRIPTS_DIR / "kb"))
from common import load_bib_entries


def load(text):
    with tempfile.TemporaryDirectory() as tmp:
        path = Path(tmp) / "references.bib"
        path.write_text(text, encoding="utf-8")
        return load_bib_entries(path)


class UnterminatedBibEntryTests(unittest.TestCase):
    def test_truncated_entry_at_eof_is_rejected(self):
        with self.assertRaisesRegex(ValueError, "Unterminated BibTeX entry: k2020"):
            load("@article{k2020, title = {Foo}, year = {2020}\n")

    def test_missing_close_does_not_swallow_next_entry(self):
        with self.assertRaisesRegex(ValueError, "Unterminated BibTeX entry: k"):
            load("@article{k, title = {Foo}\n@article{k2, title = {Bar}}\n")

    def test_unterminated_string_directive_is_rejected(self):
        with self.assertRaisesRegex(ValueError, "Unterminated BibTeX @string"):
            load("@string{foo = {Bar}\n@article{k, title = {Foo}}\n")

    def test_at_sign_inside_braced_value_still_parses(self):
        entries = load("@misc{k, note = {mail a@b.example}, title = {T}}\n"
                       "@misc{k2, title = {U}}\n")
        self.assertEqual([entry.key for entry in entries], ["k", "k2"])


if __name__ == "__main__":
    unittest.main()
