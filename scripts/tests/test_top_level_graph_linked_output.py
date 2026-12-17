"""The top-level graph output must not write through a link.

The existing guard only refused an output that aliased the input graph:
a symlink to some other regular file passed stat() (which follows the
link), a dangling symlink looked like a missing output, and a hard link
to another file was a regular file -- so open(..., 'w') overwrote, or
silently created, a file the caller never named.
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


class LinkedOutputTests(unittest.TestCase):
    def run_graph(self, source, output):
        return subprocess.run(
            [sys.executable, str(SCRIPT), str(source), str(output)],
            capture_output=True, text=True, timeout=30)

    def make_source(self, directory):
        source = Path(directory) / "graph.json"
        source.write_text(json.dumps(GRAPH), encoding="utf-8")
        return source

    def test_symlinked_output_is_refused(self):
        with tempfile.TemporaryDirectory() as directory:
            source = self.make_source(directory)
            victim = Path(directory) / "victim.txt"
            victim.write_text("keep", encoding="utf-8")
            output = Path(directory) / "graph.dot"
            output.symlink_to(victim)
            result = self.run_graph(source, output)
            self.assertNotEqual(result.returncode, 0,
                                result.stdout + result.stderr)
            self.assertNotIn("Traceback", result.stderr)
            self.assertEqual(victim.read_text(encoding="utf-8"), "keep")

    def test_dangling_symlinked_output_is_refused(self):
        with tempfile.TemporaryDirectory() as directory:
            source = self.make_source(directory)
            elsewhere = Path(directory) / "elsewhere.txt"
            output = Path(directory) / "graph.dot"
            output.symlink_to(elsewhere)
            result = self.run_graph(source, output)
            self.assertNotEqual(result.returncode, 0,
                                result.stdout + result.stderr)
            self.assertNotIn("Traceback", result.stderr)
            self.assertFalse(elsewhere.exists())

    def test_hard_linked_output_is_refused(self):
        with tempfile.TemporaryDirectory() as directory:
            source = self.make_source(directory)
            victim = Path(directory) / "victim.txt"
            victim.write_text("keep", encoding="utf-8")
            output = Path(directory) / "graph.dot"
            os.link(victim, output)
            result = self.run_graph(source, output)
            self.assertNotEqual(result.returncode, 0,
                                result.stdout + result.stderr)
            self.assertNotIn("Traceback", result.stderr)
            self.assertEqual(victim.read_text(encoding="utf-8"), "keep")

    def test_plain_output_is_written(self):
        with tempfile.TemporaryDirectory() as directory:
            source = self.make_source(directory)
            output = Path(directory) / "graph.dot"
            result = self.run_graph(source, output)
            self.assertEqual(result.returncode, 0,
                             result.stdout + result.stderr)
            self.assertIn("digraph ArkLibTopLevel",
                          output.read_text(encoding="utf-8"))


if __name__ == "__main__":
    unittest.main()
