"""The text summary must group by whole module-name components.

`ArkLib.«Data.Science».Foo` lives in category `«Data.Science»` (the
top-level graph already reads it that way), but the text summary split
the name on every dot and filed it under a bogus `«DATA` heading.
"""
import sys
import tempfile
import unittest
from pathlib import Path

SCRIPTS_DIR = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(SCRIPTS_DIR / "dependency_analysis"))
import generate_dependency_graph as gdg


class QuotedCategorySummaryTests(unittest.TestCase):
    def test_quoted_category_with_dot_is_one_heading(self):
        graph = {
            "ArkLib.«Data.Science».Foo": ["ArkLib.Bar.Baz"],
            "ArkLib.Bar.Baz": [],
        }
        with tempfile.TemporaryDirectory() as tmp:
            out = Path(tmp) / "summary.txt"
            gdg.generate_text_summary(graph, str(out))
            text = out.read_text(encoding="utf-8")
        self.assertIn("«DATA.SCIENCE» MODULES:", text)
        self.assertNotIn("«DATA MODULES:", text)
        self.assertIn("ArkLib.«Data.Science».Foo (0 dependencies)", text)

    def test_module_components(self):
        self.assertEqual(
            gdg.module_components("ArkLib.«Data.Science».Foo"),
            ["ArkLib", "«Data.Science»", "Foo"],
        )
        self.assertEqual(
            gdg.module_components("ArkLib.Data.Foo"),
            ["ArkLib", "Data", "Foo"],
        )


if __name__ == "__main__":
    unittest.main()
