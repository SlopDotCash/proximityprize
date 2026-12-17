"""The top-level graph generator must fail cleanly on a malformed graph.

Unlike the explorer, it indexed ``nodes``/``edges`` and their
``id``/``source``/``target`` fields without validating the shape, so a
wrong-shape graph (or a missing input file) crashed with a traceback
instead of a clean error naming the input.
"""
import json
import subprocess
import sys
import tempfile
import unittest
from pathlib import Path

SCRIPT = (Path(__file__).resolve().parents[1]
          / "dependency_analysis/generate_top_level_graph.py")


class TopLevelGraphMalformedTest(unittest.TestCase):
    def run_generator(self, payload):
        with tempfile.TemporaryDirectory() as directory:
            graph = Path(directory) / "graph.json"
            if payload is not None:
                graph.write_text(payload, encoding="utf-8")
            return subprocess.run(
                [sys.executable, str(SCRIPT), str(graph),
                 str(Path(directory) / "out.dot")],
                capture_output=True, text=True)

    def test_malformed_graphs_fail_without_traceback(self):
        for payload in (
            "[]",
            json.dumps({"nodes": [{"id": 7}], "edges": []}),
            json.dumps({"nodes": [], "edges": [{"source": "ArkLib.A"}]}),
            json.dumps({"nodes": []}),
            "not json",
            None,  # missing input file
        ):
            with self.subTest(payload=payload):
                result = self.run_generator(payload)
                self.assertEqual(result.returncode, 1,
                                 result.stdout + result.stderr)
                self.assertNotIn("Traceback", result.stderr)
                self.assertIn("Error", result.stderr)

    def test_valid_graph_still_generates(self):
        result = self.run_generator(json.dumps({
            "nodes": [{"id": "ArkLib.Data.Foo", "type": "internal"}],
            "edges": [],
        }))
        self.assertEqual(result.returncode, 0, result.stdout + result.stderr)
        self.assertIn("Categories: 1", result.stdout)


if __name__ == "__main__":
    unittest.main()
