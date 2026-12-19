"""Quoted spellings of one module count once in the top-level graph.

category_of already lands ``ArkLib.«Data».Foo`` and
``«ArkLib».Data.Foo`` in category Data, but the category total was a
set of the raw ids, so the same module spelled three ways counted as
three modules. The dependency generator canonicalises these spellings
for its graph nodes and the explorer merges them on load; the
top-level graph must count the canonical module once, for node ids
and for edge endpoints alike.
"""
import json
import sys
import tempfile
import unittest
from pathlib import Path

SCRIPTS_DIR = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(SCRIPTS_DIR / "dependency_analysis"))
import generate_top_level_graph as top


class CanonicalCountTest(unittest.TestCase):
    def test_quoted_spellings_count_as_one_module(self):
        graph = {
            "nodes": [
                {"id": "ArkLib.Data.Foo", "type": "module"},
                {"id": "ArkLib.«Data».Foo", "type": "module"},
                {"id": "«ArkLib».Data.Foo", "type": "module"},
                {"id": "ArkLib.Data.Bar", "type": "module"},
            ],
            "edges": [
                {"source": "ArkLib.«Data».Foo",
                 "target": "ArkLib.Logic.Baz"},
            ],
        }
        with tempfile.TemporaryDirectory() as tmp:
            src = Path(tmp) / "graph.json"
            out = Path(tmp) / "top.dot"
            src.write_text(json.dumps(graph), encoding="utf-8")
            top.generate_top_level_graph(str(src), str(out))
            dot = out.read_text(encoding="utf-8")
        self.assertIn('"Data" [label="Data\\n(2 modules)"', dot)
        self.assertIn('"Logic" [label="Logic\\n(1 modules)"', dot)


if __name__ == "__main__":
    unittest.main()
