#!/usr/bin/env python3
"""A deeply nested dependency graph must fail cleanly, not traceback.

``json.load`` raises ``RecursionError`` (not ``JSONDecodeError``) on a
deeply nested document, and ``main`` catches only ``OSError`` and
``ValueError``, so a nested graph crashed with a traceback instead of the
clean malformed-graph error every other wrong-shape input gets.
"""
import subprocess
import sys
import tempfile
import unittest
from pathlib import Path

SCRIPT = (Path(__file__).resolve().parents[1]
          / "dependency_analysis/generate_top_level_graph.py")


class TopLevelGraphNestedJsonTest(unittest.TestCase):
    def test_deeply_nested_graph_fails_without_traceback(self):
        with tempfile.TemporaryDirectory() as directory:
            graph = Path(directory) / "graph.json"
            graph.write_text("[" * 10000 + "]" * 10000, encoding="utf-8")
            result = subprocess.run(
                [sys.executable, str(SCRIPT), str(graph),
                 str(Path(directory) / "out.dot")],
                capture_output=True, text=True)
            self.assertEqual(result.returncode, 1,
                             result.stdout + result.stderr)
            self.assertNotIn("Traceback", result.stderr)
            self.assertIn("Error", result.stderr)


if __name__ == "__main__":
    unittest.main()
