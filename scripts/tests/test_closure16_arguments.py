"""Argument validation for the l16 ArkLib closure scanner.

A missing root, no start module, or a start module with no file all
printed "modules in ArkLib closure: 0" and exited 0,
indistinguishable from a clean audit; a module reached only through
`import all` never entered the closure at all.
"""
import tempfile
import subprocess
import sys
import unittest
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
PROBE = ROOT / "scripts/probes/audits_2026_11_28/l16/closure16.py"


class Closure16Arguments(unittest.TestCase):
    def run_probe(self, *args, cwd=None):
        return subprocess.run(
            [sys.executable, str(PROBE), *args],
            capture_output=True, text=True, timeout=120, cwd=cwd or ROOT,
        )

    def assert_refused(self, *args, cwd=None):
        result = self.run_probe(*args, cwd=cwd)
        self.assertNotEqual(result.returncode, 0, result.stdout)
        self.assertNotIn("Traceback", result.stderr)
        return result

    def make_root(self, directory):
        root = Path(directory)
        (root / "ArkLib").mkdir()
        (root / "ArkLib" / "A.lean").write_text(
            "import all ArkLib.B\ntheorem a : True := trivial\n",
            encoding="utf-8")
        (root / "ArkLib" / "B.lean").write_text(
            "theorem b : True := by sorry\n", encoding="utf-8")
        return root

    def test_invalid_arguments_refused(self):
        with tempfile.TemporaryDirectory() as directory:
            root = self.make_root(directory)
            for args in [(str(root),), (str(root / "missing"), "ArkLib.A"),
                         (str(root), "ArkLib.Missing"), (str(root), "..A"),
                         (str(root), "ArkLib..A")]:
                with self.subTest(args=args):
                    result = self.assert_refused(*args)
                    self.assertNotIn("modules in ArkLib closure",
                                     result.stdout)

    def test_valid_scan_follows_import_all(self):
        with tempfile.TemporaryDirectory() as directory:
            root = self.make_root(directory)
            result = self.run_probe(str(root), "ArkLib.A")
            self.assertEqual(result.returncode, 0, result.stderr)
            self.assertIn("modules in ArkLib closure: 2", result.stdout)
            self.assertIn("HIT", result.stdout)
            self.assertIn("ArkLib.B", result.stdout)


if __name__ == "__main__":
    unittest.main()
