"""A BibTeX entry header cut short must fail instead of being dropped.

Truncation inside an entry's braces already raises as an unterminated
entry, but truncation one character earlier -- EOF right after
``@article``, or a header whose opening brace was lost
(``@article key, ...}``) -- was skipped by the ``@`` scan, so
``sync_from_bib`` exported the remaining entries and reported success
with one reference silently missing. Free text mentioning ``@`` (an
email address in a comment, prose after ``@type``) is not an entry
header and must keep loading.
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


class TruncatedHeaderTests(unittest.TestCase):
    def test_eof_after_entry_type_is_rejected(self):
        with self.assertRaisesRegex(ValueError, "Unterminated BibTeX entry: @article"):
            load("@article{ok2020, title = {T}}\n\n@article")

    def test_eof_after_entry_type_and_whitespace_is_rejected(self):
        with self.assertRaisesRegex(ValueError, "Unterminated BibTeX entry: @misc"):
            load("@article{ok2020, title = {T}}\n\n@misc  \n")

    def test_missing_opening_brace_is_rejected(self):
        with self.assertRaisesRegex(ValueError, "missing opening brace: @article lost2021"):
            load("@article{ok2020, title = {T}}\n\n"
                 "@article lost2021, title = {Lost}}\n")

    def test_eof_after_entry_key_is_rejected(self):
        with self.assertRaisesRegex(ValueError, "missing opening brace: @article lost2021"):
            load("@article{ok2020, title = {T}}\n\n@article lost2021")

    def test_eof_after_entry_key_and_whitespace_is_rejected(self):
        with self.assertRaisesRegex(ValueError, "missing opening brace: @article lost2021"):
            load("@article{ok2020, title = {T}}\n\n@article lost2021  \n")

    def test_field_assignment_without_brace_or_comma_is_rejected(self):
        with self.assertRaisesRegex(ValueError, "missing opening brace: @article lost2021"):
            load("@article{ok2020, title = {T}}\n\n"
                 "@article lost2021 title = {Lost}}\n")

    def test_prose_words_after_at_type_still_load(self):
        entries = load("see @article for the entry format\n"
                       "@article{ok2020, title = {T}}\n")
        self.assertEqual([entry.key for entry in entries], ["ok2020"])

    def test_email_in_comment_still_loads(self):
        entries = load("% contact foo@bar.example for details\n"
                       "@article{ok2020, title = {T}}\n")
        self.assertEqual([entry.key for entry in entries], ["ok2020"])

    def test_prose_after_at_type_still_loads(self):
        entries = load("% see @article for the entry format\n"
                       "@article{ok2020, title = {T}}\n")
        self.assertEqual([entry.key for entry in entries], ["ok2020"])

    def test_normal_entries_still_load(self):
        entries = load("@article{ok2020, title = {T}}\n"
                       "@misc(ok2021, title = {U})\n")
        self.assertEqual([entry.key for entry in entries], ["ok2020", "ok2021"])


if __name__ == "__main__":
    unittest.main()
