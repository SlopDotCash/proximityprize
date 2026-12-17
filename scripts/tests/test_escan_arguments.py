"""Argument validation for the import-closure escape scanner.

No modules, a missing root, or a target module with no file all
printed "total hits: 0" and exited 0, indistinguishable from a
clean audit.
"""
import tempfile
import subprocess
import sys
import unittest
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
PROBE = ROOT / "scripts/probes/audits_2026_11_28/p2e8x_tools/escan.py"


class EscanArguments(unittest.TestCase):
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
        (root / "A.lean").write_text("import B\ntheorem a : True := trivial\n",
                                     encoding="utf-8")
        (root / "B.lean").write_text("theorem b : True := by sorry\n",
                                     encoding="utf-8")
        return root

    def test_invalid_arguments_refused(self):
        with tempfile.TemporaryDirectory() as directory:
            root = self.make_root(directory)
            for args in [(str(root),), (str(root / "missing"), "A"),
                         (str(root), "Missing"), (str(root), "..A"),
                         (str(root), "A..B")]:
                with self.subTest(args=args):
                    result = self.assert_refused(*args)
                    self.assertNotIn("total hits: 0", result.stdout)

    def test_valid_scan_still_reports_hits(self):
        with tempfile.TemporaryDirectory() as directory:
            root = self.make_root(directory)
            result = self.run_probe(str(root), "A")
            self.assertEqual(result.returncode, 0, result.stderr)
            self.assertIn("total hits: 1", result.stdout)



if __name__ == "__main__":
    unittest.main()
