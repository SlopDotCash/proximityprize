"""Argument validation for the j-resolved R1 bound table.

An NMAX below the first table row (n=8) printed the header alone
and exited 0; extra arguments were dropped.
"""
import subprocess
import sys
import unittest
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
PROBE = ROOT / "scripts/probes/list_inverse_theorem/inv_r1_bound2.py"


class InvR1Bound2Arguments(unittest.TestCase):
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

    def test_invalid_arguments_refused(self):
        for args in [("4",), ("0",), ("-8",), ("8", "EXTRA"), ("x",)]:
            with self.subTest(args=args):
                result = self.assert_refused(*args)
                self.assertNotIn("maxB/P", result.stdout)

    def test_valid_table_still_runs(self):
        result = self.run_probe("8")
        self.assertEqual(result.returncode, 0, result.stderr)
        self.assertIn("maxB/P", result.stdout)



if __name__ == "__main__":
    unittest.main()
