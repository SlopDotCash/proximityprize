"""Argument validation for the import-path finder.

A nonexistent root with A == B printed the module as its own path and exited 0; a missing source module printed 'no path' and also exited 0."""
import subprocess
import sys
import tempfile
import unittest
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
PROBE = ROOT / "scripts/probes/audits_2026_11_28/tools/importpath.py"


class ImportpathArguments(unittest.TestCase):
    def run_probe(self, *args, cwd=None):
        return subprocess.run([sys.executable, str(PROBE), *args],
                              capture_output=True, text=True, timeout=120,
                              cwd=cwd or PROBE.parent)

    def assert_refused(self, *args, cwd=None):
        result = self.run_probe(*args, cwd=cwd)
        self.assertNotEqual(result.returncode, 0, result.stdout)
        self.assertNotIn("Traceback", result.stderr)
        return result


    def make_root(self, d):
        root = Path(d)
        (root / "A.lean").write_text("import Foo\n", encoding="utf-8")
        (root / "Foo.lean").write_text("def y := 1\n", encoding="utf-8")
        return root

    def test_module_paths_stay_below_root(self):
        with tempfile.TemporaryDirectory() as d:
            root = Path(d) / "src"
            root.mkdir()
            (Path(d) / "Outside.lean").write_text("import Foo\n")
            (root / "Escape.lean").symlink_to(Path(d) / "Outside.lean")
            for token in (str(Path(d) / "Outside"), "«..».Outside", "Escape"):
                self.assert_refused(str(root), token, "Foo")

    def test_import_continuation_and_quoted_directories(self):
        with tempfile.TemporaryDirectory() as d:
            root = Path(d)
            (root / "A.lean").write_text("/- /- nested -/\nimport Ghost\n-/\nimport\n  «Foo.Bar».«A-B»\n")
            (root / "Foo.Bar").mkdir()
            (root / "Foo.Bar/A-B.lean").write_text("public import Actual\n")
            result = self.run_probe(str(root), "A", "Actual")
            self.assertEqual(result.returncode, 0, result.stderr)
            self.assertIn("Actual", result.stdout)

    def test_invalid_arguments_refused(self):
        with tempfile.TemporaryDirectory() as d:
            root = self.make_root(d)
            self.assert_refused(str(root / "missing"), "Foo", "Foo")
            self.assert_refused(str(root), "Missing", "Foo")
            self.assert_refused(str(root), "..A", "Foo")
            result = self.assert_refused(str(root), "A", "Bar")
            self.assertIn("no path", result.stdout)

    def test_valid_path_still_works(self):
        with tempfile.TemporaryDirectory() as d:
            root = self.make_root(d)
            result = self.run_probe(str(root), "A", "Foo")
            self.assertEqual(result.returncode, 0, result.stderr)
            self.assertEqual(result.stdout.split(), ["A", "Foo"])


if __name__ == "__main__":
    unittest.main()
