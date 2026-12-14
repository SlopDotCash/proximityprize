"""A bare BibTeX value is a number or a defined macro, not a literal."""
import sys
import unittest
from pathlib import Path

SCRIPTS_DIR = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(SCRIPTS_DIR / "kb"))
import common


class BareValueMacroTests(unittest.TestCase):
    def test_punctuated_undefined_macro_is_rejected(self):
        for body in ("title = hello;world", "journal = foo.bar",
                     "title = foo/bar"):
            with self.subTest(body=body):
                with self.assertRaises(ValueError):
                    common.parse_bib_fields(body, {})

    def test_number_month_and_defined_macro_still_expand(self):
        fields = common.parse_bib_fields(
            "year = 2020, month = jan, journal = j-acm_2",
            {"j-acm_2": "JACM"})
        self.assertEqual(fields, {"year": "2020", "month": "January",
                                  "journal": "JACM"})

    def test_braced_punctuation_still_literal(self):
        fields = common.parse_bib_fields("title = {Hello; world}", {})
        self.assertEqual(fields, {"title": "Hello; world"})
        with self.assertRaises(ValueError):
            common.parse_bib_fields("title = hello", {})


if __name__ == "__main__":
    unittest.main()
