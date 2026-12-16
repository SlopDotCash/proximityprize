"""Dependency graph loaders must reject duplicate JSON keys.

Plain ``json.load`` keeps the last duplicate silently, so a graph spelled
``{"nodes": [...], "nodes": [], "edges": []}`` dropped the first node list
and both the explorer and the top-level generator reported on the smaller
graph as if it were the whole one. The generator never emits duplicates.
"""
import json
import subprocess
import sys
import tempfile
import unittest
from pathlib import Path

SCRIPTS = Path(__file__).resolve().parents[1] / "dependency_analysis"
DUPLICATE = (
    '{"nodes": [{"id": "ArkLib.First", "type": "internal"}],'
    ' "nodes": [], "edges": []}'
)
VALID = json.dumps({
    "nodes": [{"id": "ArkLib.Data.Foo", "type": "internal"}],
    "edges": [],
})


class DuplicateKeyGraphTest(unittest.TestCase):
    def run_tool(self, script, payload, *extra):
        with tempfile.TemporaryDirectory() as directory:
            graph = Path(directory) / "graph.json"
            graph.write_text(payload, encoding="utf-8")
            return subprocess.run(
                [sys.executable, str(SCRIPTS / script), str(graph),
                 *[arg.format(dir=directory) for arg in extra]],
                capture_output=True, text=True)

    def test_explorer_rejects_duplicate_keys(self):
        result = self.run_tool("explore_dependencies.py", DUPLICATE)
        self.assertEqual(result.returncode, 1, result.stdout + result.stderr)
        self.assertIn("duplicate key", result.stdout + result.stderr)
        self.assertNotIn("Traceback", result.stderr)

    def test_top_level_generator_rejects_duplicate_keys(self):
        result = self.run_tool(
            "generate_top_level_graph.py", DUPLICATE, "{dir}/out.dot")
        self.assertEqual(result.returncode, 1, result.stdout + result.stderr)
        self.assertIn("duplicate key", result.stdout + result.stderr)
        self.assertNotIn("Traceback", result.stderr)

    def test_valid_graph_still_loads_and_generates(self):
        explored = self.run_tool("explore_dependencies.py", VALID)
        self.assertEqual(explored.returncode, 0, explored.stdout + explored.stderr)
        self.assertIn("Loaded 1 nodes and 0 edges", explored.stdout)
        generated = self.run_tool(
            "generate_top_level_graph.py", VALID, "{dir}/out.dot")
        self.assertEqual(generated.returncode, 0,
                         generated.stdout + generated.stderr)
        self.assertIn("Categories: 1", generated.stdout)


if __name__ == "__main__":
    unittest.main()
