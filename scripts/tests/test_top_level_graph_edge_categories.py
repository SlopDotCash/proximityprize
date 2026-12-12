#!/usr/bin/env python3
"""Edge-only categories must be labelled and counted in the top-level graph.

Categories were collected from `nodes` only, so a category named solely by
an edge endpoint appeared in the DOT output as an unlabelled implicit node
with no module count, and the printed category total under-reported it.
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


class TopLevelGraphEdgeCategoryTests(unittest.TestCase):
    def test_edge_only_category_is_labelled_and_counted(self):
        with tempfile.TemporaryDirectory() as directory:
            source = Path(directory) / "in.json"
            output = Path(directory) / "out.dot"
            source.write_text(json.dumps({
                "nodes": [{"id": "ArkLib.Data.Foo"}],
                "edges": [{"source": "ArkLib.Algebra.Bar",
                           "target": "ArkLib.Data.Foo"}],
            }), encoding="utf-8")
            GTLG.generate_top_level_graph(str(source), str(output))
            dot = output.read_text(encoding="utf-8")
            self.assertIn('"Algebra" [label="Algebra\\n(1 modules)"', dot)
            self.assertIn('"Data" -> "Algebra";', dot)


if __name__ == "__main__":
    unittest.main()
