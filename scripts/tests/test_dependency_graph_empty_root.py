"""An existing root with no Lean files must not yield an empty graph.

A mistyped ``--root`` pointing at an existing but wrong directory
scanned zero Lean files and still wrote empty DOT/JSON/text graphs
with a success exit, indistinguishable from a fresh run over a
library with no modules.
"""
import subprocess
import sys
import tempfile
import unittest
from pathlib import Path

SCRIPT = (Path(__file__).resolve().parents[1]
          / "dependency_analysis" / "generate_dependency_graph.py")


class EmptyRootTests(unittest.TestCase):
    def test_root_without_lean_files_fails_without_writing(self):
        with tempfile.TemporaryDirectory() as directory:
            root = Path(directory) / "root"
            root.mkdir()
            out = Path(directory) / "graphs"
            result = subprocess.run(
                [sys.executable, str(SCRIPT), "--root", str(root),
                 "--output-dir", str(out), "--format", "all"],
                capture_output=True, text=True)
            self.assertNotEqual(result.returncode, 0,
                                result.stdout + result.stderr)
            self.assertFalse((out / "arklib_dependencies.json").exists())
            self.assertFalse((out / "arklib_dependencies.dot").exists())


if __name__ == "__main__":
    unittest.main()
