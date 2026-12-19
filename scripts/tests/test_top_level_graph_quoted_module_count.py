"""Quoted and plain spellings of one module count once per category.

``category_of`` lands ``«ArkLib».Data.Foo``, ``ArkLib.«Data».Foo`` and
``ArkLib.Data.Foo`` in category ``Data``, but the category set keyed on
the raw id, so the three spellings of one module inflated the DOT
label's module count. ``explore_dependencies`` canonicalises the same
JSON's spellings into one node.
"""
import json
import sys
import tempfile
import unittest
from pathlib import Path

SCRIPTS_DIR = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(SCRIPTS_DIR / "dependency_analysis"))
import generate_top_level_graph as top


class QuotedModuleCountTest(unittest.TestCase):
    def test_spellings_of_one_module_count_once(self):
        graph = {
            "nodes": [
                {"id": "ArkLib.Data.Foo"},
                {"id": "«ArkLib».Data.Foo"},
                {"id": "ArkLib.Data.Bar"},
                {"id": "ArkLib.Other.Baz"},
            ],
            "edges": [
                {"source": "ArkLib.«Data».Foo",
                 "target": "ArkLib.Other.Baz"},
            ],
        }
        with tempfile.TemporaryDirectory() as tmp:
            source = Path(tmp) / "graph.json"
            output = Path(tmp) / "graph.dot"
            source.write_text(json.dumps(graph), encoding="utf-8")
            top.generate_top_level_graph(str(source), str(output))
            dot = output.read_text(encoding="utf-8")
        self.assertIn('"Data" [label="Data\\n(2 modules)"', dot)
        self.assertIn('"Other" [label="Other\\n(1 modules)"', dot)


if __name__ == "__main__":
    unittest.main()
