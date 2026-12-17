"""Dependency graph loaders must refuse duplicate JSON keys.

Plain ``json.load`` keeps the last duplicate silently, so a graph with a
duplicated ``"nodes"``/``"edges"`` key (e.g. from a bad merge) was
explored, and its top-level graph generated, from whichever copy happened
to come last -- the same silent last-wins the kb loaders already refuse.
"""
import io
import subprocess
import sys
import tempfile
import unittest
from contextlib import redirect_stderr, redirect_stdout
from pathlib import Path
from unittest.mock import patch

SCRIPTS_DIR = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(SCRIPTS_DIR / "dependency_analysis"))
import explore_dependencies as explore

TOP_LEVEL = SCRIPTS_DIR / "dependency_analysis/generate_top_level_graph.py"
DUPLICATE = (
    '{"nodes": [{"id": "ArkLib.Data.Foo", "type": "internal"}],'
    ' "nodes": [], "edges": []}'
)
VALID = (
    '{"nodes": [{"id": "ArkLib.Data.Foo", "type": "internal"}],'
    ' "edges": []}'
)


class DuplicateKeysTest(unittest.TestCase):
    def write_graph(self, directory, payload):
        path = Path(directory) / "graph.json"
        path.write_text(payload, encoding="utf-8")
        return path

    def test_explorer_refuses_duplicate_keys(self):
        with tempfile.TemporaryDirectory() as d:
            path = self.write_graph(d, DUPLICATE)
            out, err = io.StringIO(), io.StringIO()
            with patch.object(sys, "argv",
                              ["explore_dependencies.py", str(path)]), \
                    redirect_stdout(out), redirect_stderr(err):
                code = explore.main()
            self.assertEqual(code, 1)
            self.assertIn("duplicate key", out.getvalue() + err.getvalue())

    def test_top_level_generator_refuses_duplicate_keys(self):
        with tempfile.TemporaryDirectory() as d:
            path = self.write_graph(d, DUPLICATE)
            result = subprocess.run(
                [sys.executable, str(TOP_LEVEL), str(path),
                 str(Path(d) / "out.dot")],
                capture_output=True, text=True)
            self.assertEqual(result.returncode, 1,
                             result.stdout + result.stderr)
            self.assertIn("duplicate key", result.stderr)
            self.assertNotIn("Traceback", result.stderr)

    def test_valid_graph_still_loads(self):
        with tempfile.TemporaryDirectory() as d:
            path = self.write_graph(d, VALID)
            data = explore.load_dependencies(str(path))
            self.assertEqual(len(data["nodes"]), 1)


if __name__ == "__main__":
    unittest.main()
