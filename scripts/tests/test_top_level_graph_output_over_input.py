"""The top-level graph output must not overwrite its input graph.

Pointing the DOT output at the input JSON (directly, through a symlink,
or through a hard link) truncated the dependency graph and replaced it
with DOT text, destroying the input the explorer and this generator
both read.
"""
import json
import os
import subprocess
import sys
import tempfile
import unittest
from pathlib import Path

SCRIPT = (Path(__file__).resolve().parents[1]
          / "dependency_analysis" / "generate_top_level_graph.py")
GRAPH = {"nodes": [{"id": "ArkLib.Data.Foo"}], "edges": []}


class OutputOverInputTests(unittest.TestCase):
    def run_graph(self, source, output):
        return subprocess.run(
            [sys.executable, str(SCRIPT), str(source), str(output)],
            capture_output=True, text=True)

    def test_output_is_input(self):
        with tempfile.TemporaryDirectory() as directory:
            source = Path(directory) / "graph.json"
            source.write_text(json.dumps(GRAPH), encoding="utf-8")
            result = self.run_graph(source, source)
            self.assertNotEqual(result.returncode, 0,
                                result.stdout + result.stderr)
            self.assertEqual(json.loads(source.read_text()), GRAPH)

    def test_output_symlinks_to_input(self):
        with tempfile.TemporaryDirectory() as directory:
            source = Path(directory) / "graph.json"
            source.write_text(json.dumps(GRAPH), encoding="utf-8")
            output = Path(directory) / "graph.dot"
            output.symlink_to(source)
            result = self.run_graph(source, output)
            self.assertNotEqual(result.returncode, 0,
                                result.stdout + result.stderr)
            self.assertEqual(json.loads(source.read_text()), GRAPH)

    def test_output_hard_links_input(self):
        with tempfile.TemporaryDirectory() as directory:
            source = Path(directory) / "graph.json"
            source.write_text(json.dumps(GRAPH), encoding="utf-8")
            output = Path(directory) / "graph.dot"
            os.link(source, output)
            result = self.run_graph(source, output)
            self.assertNotEqual(result.returncode, 0,
                                result.stdout + result.stderr)
            self.assertEqual(json.loads(source.read_text()), GRAPH)


if __name__ == "__main__":
    unittest.main()
