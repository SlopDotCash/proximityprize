#!/usr/bin/env python3
"""Quoted and plain spellings of one module count once per category.

`category_of` already canonicalises a quoted root/category
(`«ArkLib».«Data».Foo` is category `Data`), and explore_dependencies
merges quoted spellings of a whole id into one node. The top-level
graph counted the raw spellings, so a graph naming one module both
ways labelled its category with an inflated module count.
"""
import importlib.util
import json
from pathlib import Path
import tempfile
import unittest

SCRIPTS = Path(__file__).resolve().parents[1]
SPEC = importlib.util.spec_from_file_location(
    "generate_top_level_graph",
    SCRIPTS / "dependency_analysis" / "generate_top_level_graph.py")
GTLG = importlib.util.module_from_spec(SPEC)
SPEC.loader.exec_module(GTLG)


class TopLevelGraphCanonicalCountTests(unittest.TestCase):
    def test_quoted_spelling_of_a_module_counts_once(self):
        with tempfile.TemporaryDirectory() as directory:
            source = Path(directory) / "in.json"
            output = Path(directory) / "out.dot"
            source.write_text(json.dumps({
                "nodes": [
                    {"id": "ArkLib.Data.Foo"},
                    {"id": "«ArkLib».«Data».Foo"},
                    {"id": "ArkLib.Data.Baz"},
                ],
                "edges": [
                    {"source": "ArkLib.«Data».Foo",
                     "target": "ArkLib.Algebra.Bar"},
                ],
            }), encoding="utf-8")
            GTLG.generate_top_level_graph(str(source), str(output))
            dot = output.read_text(encoding="utf-8")
            # Foo (however spelled) and Baz: two Data modules, not three.
            self.assertIn('"Data" [label="Data\\n(2 modules)"', dot)
            self.assertIn('"Algebra" [label="Algebra\\n(1 modules)"', dot)


if __name__ == "__main__":
    unittest.main()
