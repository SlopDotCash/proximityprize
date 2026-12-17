"""Malformed module ids have no top-level category.

``category_of`` took the text up to the first ``»`` as the category
without checking that the quoted spelling is the whole component, so
``ArkLib.«»`` formed a phantom ``«»`` category and
``ArkLib.«Data»Foo`` -- not a module id at all, the component is glued
to trailing text with no dot -- was counted under ``Data``.  A plain
component containing whitespace (``ArkLib.Data Foo.Bar``) likewise
became a category spelled with a space.  Each invented a DOT category
node with a module count for a node the dependency generator never
emitted.
"""
import importlib.util
from pathlib import Path
import unittest

spec = importlib.util.spec_from_file_location(
    "generate_top_level_graph",
    Path(__file__).resolve().parents[1]
    / "dependency_analysis" / "generate_top_level_graph.py")
graph = importlib.util.module_from_spec(spec)
spec.loader.exec_module(graph)


class MalformedCategoryTests(unittest.TestCase):
    def test_empty_quoted_category_has_no_category(self):
        self.assertIsNone(graph.category_of("ArkLib.«».Foo"))
        self.assertIsNone(graph.category_of("ArkLib.«»"))

    def test_text_glued_after_quoted_category_has_no_category(self):
        self.assertIsNone(graph.category_of("ArkLib.«Data»Foo"))
        self.assertIsNone(graph.category_of("ArkLib.«Data.Science»Foo.Bar"))

    def test_plain_category_with_whitespace_has_no_category(self):
        self.assertIsNone(graph.category_of("ArkLib.Data Foo.Bar"))
        self.assertIsNone(graph.category_of("ArkLib.Data«Foo».Bar"))

    def test_well_formed_categories_still_resolve(self):
        self.assertEqual(graph.category_of("ArkLib.Data.Foo"), "Data")
        self.assertEqual(graph.category_of("ArkLib.«Data».Foo"), "Data")
        self.assertEqual(graph.category_of("ArkLib.«Data»"), "Data")
        self.assertEqual(
            graph.category_of("ArkLib.«Data.Science».Foo"), "«Data.Science»")
        self.assertEqual(graph.category_of("«ArkLib».Data.Foo"), "Data")


if __name__ == "__main__":
    unittest.main()
