"""Argument validation for the import-closure membership probe.

A nonexistent root and root module reported every target False with closure size 1 and exited 0; no targets at all also exited 0."""
import subprocess
import sys
import tempfile
import unittest
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
PROBE = ROOT / "scripts/probes/audits_2026_11_28/tools/in_root.py"


class InRootArguments(unittest.TestCase):
    def run_probe(self, *args, cwd=None):
        return subprocess.run([sys.executable, str(PROBE), *args],
                              capture_output=True, text=True, timeout=120,
                              cwd=cwd or PROBE.parent)

    def assert_refused(self, *args, cwd=None):
        result = self.run_probe(*args, cwd=cwd)
        self.assertNotEqual(result.returncode, 0, result.stdout)
        self.assertNotIn("Traceback", result.stderr)
        return result


    def test_invalid_arguments_refused(self):
        with tempfile.TemporaryDirectory() as d:
            root = Path(d)
            (root / "A.lean").write_text("import Foo\n", encoding="utf-8")
            (root / "Foo.lean").write_text("def y := 1\n", encoding="utf-8")
            self.assert_refused(str(root / "missing"), "Missing", "Foo")
            self.assert_refused(str(root), "Missing", "Foo")
            self.assert_refused(str(root), "A")

    def test_valid_closure_still_works(self):
        with tempfile.TemporaryDirectory() as d:
            root = Path(d)
            (root / "A.lean").write_text("import Foo\n", encoding="utf-8")
            (root / "Foo.lean").write_text("def y := 1\n", encoding="utf-8")
            result = self.run_probe(str(root), "A", "Foo", "Bar")
            self.assertEqual(result.returncode, 0, result.stderr)
            self.assertIn("Foo True", result.stdout)
            self.assertIn("Bar False", result.stdout)


if __name__ == "__main__":
    unittest.main()
