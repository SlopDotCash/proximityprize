"""Argument validation for the MCA threshold design sweep.

A budget of 0 (or less) tried no design yet printed "done; number of
beating designs: 0" and exited 0; extra arguments were dropped and a
non-numeric budget tracebacked.
"""
import subprocess
import sys
import unittest
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
PROBE = ROOT / "scripts/probes/mca_threshold_law/design_sweep.py"


class DesignSweepArguments(unittest.TestCase):
    def run_probe(self, *args):
        return subprocess.run(
            [sys.executable, str(PROBE), *args],
            capture_output=True, text=True, timeout=60, cwd=ROOT,
        )

    def assert_refused(self, *args):
        result = self.run_probe(*args)
        self.assertNotEqual(result.returncode, 0, result.stdout)
        self.assertNotIn("Traceback", result.stderr)
        return result

    def test_invalid_arguments_refused(self):
        for args in [("0",), ("-3",), ("abc",), ("10", "EXTRA")]:
            with self.subTest(args=args):
                result = self.assert_refused(*args)
                self.assertNotIn("done", result.stdout)

    def test_valid_budget_still_runs(self):
        result = self.run_probe("1")
        self.assertEqual(result.returncode, 0, result.stderr)
        self.assertIn("done; number of beating designs:", result.stdout)


if __name__ == "__main__":
    unittest.main()
