#!/usr/bin/env python3
"""explore_dependencies must refuse abbreviated option spellings.

argparse accepts any unambiguous prefix by default, so ``--inf``,
``--c``, ``--t`` or ``--p`` silently ran that mode instead of refusing
the truncated command line. The exact spellings still run.
"""
import json
import subprocess
import sys
import tempfile
import unittest
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
SCRIPT = ROOT / "scripts/dependency_analysis/explore_dependencies.py"
GRAPH = {"nodes": [{"id": "ArkLib.Foo", "type": "module"}],
         "edges": []}


class ExploreDependenciesAbbrevArguments(unittest.TestCase):
    def run_script(self, graph, *args):
        return subprocess.run(
            [sys.executable, str(SCRIPT), str(graph), *args],
            capture_output=True, text=True, timeout=60, cwd=ROOT,
        )

    def test_abbreviated_options_refused_before_loading(self):
        with tempfile.TemporaryDirectory() as directory:
            graph = Path(directory) / "graph.json"
            graph.write_text(json.dumps(GRAPH), encoding="utf-8")
            for abbreviated in (["--inf", "Foo"], ["--c", "module"],
                                ["--t", "1"], ["--p", "Foo", "Foo"],
                                ["--inter"]):
                with self.subTest(abbreviated=abbreviated):
                    result = self.run_script(graph, *abbreviated)
                    self.assertEqual(result.returncode, 2,
                                     result.stdout + result.stderr)
                    self.assertNotIn("Loaded", result.stdout)

    def test_exact_options_still_run(self):
        with tempfile.TemporaryDirectory() as directory:
            graph = Path(directory) / "graph.json"
            graph.write_text(json.dumps(GRAPH), encoding="utf-8")
            result = self.run_script(graph, "--top", "1")
            self.assertEqual(result.returncode, 0,
                             result.stdout + result.stderr)
            self.assertIn("Loaded 1 nodes and 0 edges", result.stdout)


if __name__ == "__main__":
    unittest.main()
