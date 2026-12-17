"""The top-level graph output must not be a Lean source file.

The existing guard only refused an output that aliased the input graph
or was not a regular file: an existing `.lean` source is a plain,
unlinked regular file, and a not-yet-existing `.lean` path looks like a
missing output -- so open(..., 'w') replaced (or created) it with DOT
text. A differently named symlink to a `.lean` source slipped through
the same way.
"""
import json
import subprocess
import sys
import tempfile
import unittest
from pathlib import Path

SCRIPT = (Path(__file__).resolve().parents[1]
          / "dependency_analysis" / "generate_top_level_graph.py")
GRAPH = {"nodes": [{"id": "ArkLib.Data.Foo"}], "edges": []}


class LeanOutputTests(unittest.TestCase):
    def run_graph(self, source, output):
        return subprocess.run(
            [sys.executable, str(SCRIPT), str(source), str(output)],
            capture_output=True, text=True, timeout=30)

    def make_source(self, directory):
        source = Path(directory) / "graph.json"
        source.write_text(json.dumps(GRAPH), encoding="utf-8")
        return source

    def test_existing_lean_output_is_refused(self):
        with tempfile.TemporaryDirectory() as directory:
            source = self.make_source(directory)
            victim = Path(directory) / "Foo.lean"
            victim.write_text("theorem keep : True := trivial\n",
                              encoding="utf-8")
            result = self.run_graph(source, victim)
            self.assertNotEqual(result.returncode, 0,
                                result.stdout + result.stderr)
            self.assertNotIn("Traceback", result.stderr)
            self.assertEqual(victim.read_text(encoding="utf-8"),
                             "theorem keep : True := trivial\n")

    def test_new_lean_output_is_refused(self):
        with tempfile.TemporaryDirectory() as directory:
            source = self.make_source(directory)
            for name in ("New.lean", "New.LEAN"):
                output = Path(directory) / name
                result = self.run_graph(source, output)
                self.assertNotEqual(result.returncode, 0,
                                    result.stdout + result.stderr)
                self.assertFalse(output.exists())

    def test_symlink_to_lean_output_is_refused(self):
        with tempfile.TemporaryDirectory() as directory:
            source = self.make_source(directory)
            victim = Path(directory) / "Foo.lean"
            victim.write_text("keep", encoding="utf-8")
            output = Path(directory) / "graph.dot"
            output.symlink_to(victim)
            result = self.run_graph(source, output)
            self.assertNotEqual(result.returncode, 0,
                                result.stdout + result.stderr)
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
