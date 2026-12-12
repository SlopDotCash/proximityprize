#!/usr/bin/env python3
"""Importing the same module twice is one dependency edge, not two."""
import contextlib
import io
import json
import sys
import tempfile
import unittest
from pathlib import Path

SCRIPTS_DIR = Path(__file__).resolve().parents[1]
DEP_DIR = SCRIPTS_DIR / "dependency_analysis"
sys.path.insert(0, str(DEP_DIR))
import explore_dependencies as explore
import generate_dependency_graph as gdg


class DuplicateImportEdgeTests(unittest.TestCase):
    def test_repeated_import_is_a_single_edge(self):
        with tempfile.TemporaryDirectory() as td:
            root = Path(td)
            (root / "ArkLib").mkdir()
            a = root / "ArkLib" / "A.lean"
            a.write_text(
                "import ArkLib.Core\nimport ArkLib.Core ArkLib.Core\n",
                encoding="utf-8",
            )
            graph = gdg.build_dependency_graph([str(a)], str(root))
            self.assertEqual(graph["ArkLib.Core"], ["ArkLib.A"])

            dot = root / "graph.dot"
            gdg.generate_dot_graph(graph, str(dot))
            self.assertEqual(
                dot.read_text(encoding="utf-8").count('"ArkLib.Core" -> "ArkLib.A"'),
                1,
            )

            js = root / "graph.json"
            gdg.generate_json_graph(graph, str(js))
            data = json.loads(js.read_text(encoding="utf-8"))
            self.assertEqual(len(data["edges"]), 1)

            out = io.StringIO()
            with contextlib.redirect_stdout(out):
                explore.show_module_info(data, "A")
            self.assertIn("Dependencies (1):", out.getvalue())


if __name__ == "__main__":
    unittest.main()
