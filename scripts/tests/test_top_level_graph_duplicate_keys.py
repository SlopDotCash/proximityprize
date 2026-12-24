"""Duplicate JSON keys in the input graph are refused, not last-wins.

Plain ``json.load`` keeps the last duplicate silently, so a graph
carrying two ``nodes`` lists was summarised from whichever came last
and the other list was dropped without a word.
"""
import json
import subprocess
import sys
import tempfile
import unittest
from pathlib import Path

SCRIPT = (Path(__file__).resolve().parents[1]
          / "dependency_analysis/generate_top_level_graph.py")


class TopLevelGraphDuplicateKeyTest(unittest.TestCase):
    def run_generator(self, payload):
        with tempfile.TemporaryDirectory() as directory:
            graph = Path(directory) / "graph.json"
            graph.write_text(payload, encoding="utf-8")
            output = Path(directory) / "out.dot"
            result = subprocess.run(
                [sys.executable, str(SCRIPT), str(graph), str(output)],
                capture_output=True, text=True)
            return result, output.exists()

    def test_duplicate_nodes_key_is_refused(self):
        result, output_exists = self.run_generator(
            '{"nodes": [],'
            ' "nodes": [{"id": "ArkLib.Data.Foo", "type": "internal"}],'
            ' "edges": []}')
        self.assertEqual(result.returncode, 1,
                         result.stdout + result.stderr)
        self.assertIn("duplicate key", result.stderr)
        self.assertNotIn("Traceback", result.stderr)
        self.assertFalse(output_exists)

    def test_valid_graph_still_generates(self):
        result, output_exists = self.run_generator(json.dumps({
            "nodes": [{"id": "ArkLib.Data.Foo", "type": "internal"}],
            "edges": [],
        }))
        self.assertEqual(result.returncode, 0, result.stdout + result.stderr)
        self.assertIn("Categories: 1", result.stdout)
        self.assertTrue(output_exists)


if __name__ == "__main__":
    unittest.main()
