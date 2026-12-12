"""A missing --root must fail instead of writing an empty graph."""

import subprocess
import sys
import tempfile
import unittest
from pathlib import Path

SCRIPTS_DIR = Path(__file__).resolve().parents[1]
SCRIPT = SCRIPTS_DIR / "dependency_analysis" / "generate_dependency_graph.py"


class MissingRootTests(unittest.TestCase):
    def run_graph(self, root: Path, out: Path) -> subprocess.CompletedProcess:
        return subprocess.run(
            [sys.executable, str(SCRIPT), "--root", str(root),
             "--output-dir", str(out), "--format", "json"],
            capture_output=True, text=True,
        )

    def test_missing_root_fails_without_writing_graph(self):
        with tempfile.TemporaryDirectory() as tmp:
            out = Path(tmp) / "graphs"
            result = self.run_graph(Path(tmp) / "does-not-exist", out)
            self.assertNotEqual(result.returncode, 0, result.stdout)
            self.assertIn("does-not-exist", result.stderr)
            self.assertFalse((out / "arklib_dependencies.json").exists())

    def test_file_as_root_fails_without_writing_graph(self):
        with tempfile.TemporaryDirectory() as tmp:
            root_file = Path(tmp) / "Root.lean"
            root_file.write_text("import ArkLib.Core\n", encoding="utf-8")
            out = Path(tmp) / "graphs"
            result = self.run_graph(root_file, out)
            self.assertNotEqual(result.returncode, 0, result.stdout)
            self.assertFalse((out / "arklib_dependencies.json").exists())


if __name__ == "__main__":
    unittest.main()
