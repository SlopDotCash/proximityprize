"""Argument validation for the coarse-degree order-3 probe.

An unsupported rate or budget key tracebacked with KeyError, extra
arguments were dropped, and an empty m/W window or a non-positive
lambda reported "no certifying profile" for a search that never ran.
"""
import subprocess
import sys
import unittest
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
PROBE = ROOT / "scripts/probes/fourth_order_lists/order3_dfree_probe.py"


class Order3DfreeArguments(unittest.TestCase):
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
        for args in [("3", "bls", "1", "1", "2", "1", "2"),
                     ("2", "bogus", "1", "1", "2", "1", "2"),
                     ("2", "bls", "1/0", "1", "2", "1", "2"),
                     ("2", "bls", "0", "1", "2", "1", "2"),
                     ("2", "bls", "1", "5", "2", "1", "2"),
                     ("2", "bls", "1", "1", "2", "3", "2"),
                     ("2", "bls", "1", "1", "2", "1"),
                     ("2", "bls", "1", "1", "2", "1", "2", "EXTRA")]:
            with self.subTest(args=args):
                result = self.assert_refused(*args)
                self.assertNotIn("command:", result.stdout)

    def test_valid_probe_still_runs(self):
        result = self.run_probe("2", "bls", "1", "10", "10", "5", "5")
        self.assertEqual(result.returncode, 0, result.stderr)
        self.assertIn("rate 1/2", result.stdout)


if __name__ == "__main__":
    unittest.main()
