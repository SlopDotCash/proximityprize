"""Regression tests: junk in a BibTeX field list must not drop fields.

``parse_bib_fields`` stopped parsing at the first character that could
not start a field name and returned what it had, so one stray token
(``title = {A}; author = {Smith}``) silently dropped every following
field and the entry was catalogued incomplete.
"""
import sys
import tempfile
import unittest
from pathlib import Path

SCRIPTS = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(SCRIPTS / "kb"))

from common import load_bib_entries


def load(source):
    with tempfile.TemporaryDirectory() as tmp:
        path = Path(tmp) / "refs.bib"
        path.write_text(source, encoding="utf-8")
        return load_bib_entries(path)


class BibJunkBetweenFieldsTests(unittest.TestCase):
    def test_semicolon_junk_raises_instead_of_dropping_fields(self):
        with self.assertRaises(ValueError):
            load("@misc{k, title = {A}; author = {Smith}, year = {2020}}\n")

    def test_junk_before_first_field_raises(self):
        with self.assertRaises(ValueError):
            load("@misc{k, !!!, title = {B}}\n")

    def test_well_formed_entries_still_load(self):
        entries = load(
            "@misc{k, title = {A}, author = {Smith}, year = {2020},}\n"
            "@misc{k2, title = {B}}\n"
            "@misc{k3}\n"
        )
        self.assertEqual([e.key for e in entries], ["k", "k2", "k3"])
        self.assertEqual(entries[0].fields["author"], "Smith")


if __name__ == "__main__":
    unittest.main()
