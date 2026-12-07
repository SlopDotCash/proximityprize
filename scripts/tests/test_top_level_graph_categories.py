"""Quoted module components keep their dots in the top-level graph."""
import importlib.util
from pathlib import Path
import unittest

spec = importlib.util.spec_from_file_location(
    "generate_top_level_graph",
    Path(__file__).resolve().parents[1]
    / "dependency_analysis" / "generate_top_level_graph.py")
graph = importlib.util.module_from_spec(spec)
spec.loader.exec_module(graph)


class CategoryOfTests(unittest.TestCase):
    def test_quoted_component_with_dot_is_one_category(self):
        self.assertEqual(
            graph.category_of("ArkLib.«Data.Science».Foo"), "«Data.Science»")

    def test_plain_and_non_arklib_modules(self):
        self.assertEqual(graph.category_of("ArkLib.Data.Foo"), "Data")
        self.assertIsNone(graph.category_of("ArkLib"))
        self.assertIsNone(graph.category_of("Other.Data.Foo"))


if __name__ == "__main__":
    unittest.main()
