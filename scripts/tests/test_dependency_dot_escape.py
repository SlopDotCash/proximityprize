"""DOT output must escape module names like the top-level graph does.

A guillemet-quoted component may contain a double quote or backslash
(`ArkLib.«a"b»` is a valid Lean module name). Written raw into a quoted
DOT string it terminated the string early and corrupted the graph.
"""
import sys
import tempfile
import unittest
from pathlib import Path

SCRIPTS_DIR = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(SCRIPTS_DIR / "dependency_analysis"))
import generate_dependency_graph as gdg


class DotEscapeTests(unittest.TestCase):
    def test_quote_and_backslash_in_module_names_are_escaped(self):
        graph = {'ArkLib.«a"b»': ["ArkLib.X\\Y"]}
        with tempfile.TemporaryDirectory() as tmp:
            out = Path(tmp) / "graph.dot"
            gdg.generate_dot_graph(graph, str(out))
            text = out.read_text(encoding="utf-8")
        self.assertIn(r'"ArkLib.«a\"b»" [fillcolor=lightgreen];', text)
        self.assertIn(r'"ArkLib.X\\Y" [fillcolor=lightgreen];', text)
        self.assertIn(r'"ArkLib.«a\"b»" -> "ArkLib.X\\Y";', text)
        self.assertNotIn('"ArkLib.«a"b»"', text)


if __name__ == "__main__":
    unittest.main()
