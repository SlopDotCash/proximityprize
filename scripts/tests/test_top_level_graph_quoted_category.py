"""Quoted spellings of a module must land in the same top-level category.

category_of required the literal prefix "ArkLib.", so a module spelled
«ArkLib».Data.Foo (the same module as ArkLib.Data.Foo) got no category
and vanished from the top-level graph; and ArkLib.«Data».Foo formed a
separate «Data» category from ArkLib.Data.Bar, splitting one category
into two nodes. The dependency generator canonicalises exactly these
spellings for its graph nodes.
"""
import sys
import unittest
from pathlib import Path

SCRIPTS_DIR = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(SCRIPTS_DIR / "dependency_analysis"))
import generate_top_level_graph as top


class QuotedCategoryTest(unittest.TestCase):
    def test_quoted_root_and_category_match_plain_spelling(self):
        self.assertEqual(top.category_of("«ArkLib».Data.Foo"), "Data")
        self.assertEqual(top.category_of("ArkLib.«Data».Foo"), "Data")
        self.assertEqual(top.category_of("«ArkLib».«Data».Foo"), "Data")
        self.assertEqual(top.category_of("ArkLib.Data.Foo"), "Data")

    def test_dotted_quoted_category_keeps_its_quotes(self):
        self.assertEqual(
            top.category_of("ArkLib.«Data.Science».Foo"), "«Data.Science»")
        self.assertEqual(
            top.category_of("«ArkLib».«Data.Science».Foo"), "«Data.Science»")

    def test_non_arklib_modules_have_no_category(self):
        self.assertIsNone(top.category_of("Mathlib.Data.Foo"))
        self.assertIsNone(top.category_of("«Mathlib».Data.Foo"))
        self.assertIsNone(top.category_of("ArkLib"))


if __name__ == "__main__":
    unittest.main()
