"""Argument-validation tests for probe_third_order_lists.py --search.

A reversed m or W range scanned nothing and exited 0 with no output,
indistinguishable from "no certificate exists in range".  A negative
budget exponent made the budget a fraction and likewise reported
nothing, and any unrecognised first argument fell through to the full
default verification instead of the requested search.  Such invocations
must be refused.
"""
from pathlib import Path
import subprocess
import sys
import unittest

PROBE = (Path(__file__).resolve().parents[1] / "probes"
         / "probe_third_order_lists.py")


class ThirdOrderListsArguments(unittest.TestCase):
    def run_probe(self, *args):
        return subprocess.run([sys.executable, str(PROBE), *args],
                              capture_output=True, text=True, timeout=60)

    def test_valid_search_runs(self):
        result = self.run_probe("--search", "2", "84", "84", "44", "44", "bls")
        self.assertEqual(result.returncode, 0, result.stderr)
        self.assertIn("rate 1/2: A=730487140", result.stdout)

    def test_invalid_searches_refused_without_output(self):
        cases = [
            ("--search", "2", "95", "84", "44", "60", "bls"),   # reversed m
            ("--search", "2", "84", "95", "60", "44", "bls"),   # reversed W
            ("--search", "3", "84", "95", "44", "60", "bls"),   # not a prize rate
            ("--search", "2", "0", "95", "44", "60", "bls"),
            ("--search", "2", "84", "95", "-1", "60", "bls"),
            ("--search", "2", "84", "84", "44", "44", "-1"),    # fractional budget
            ("--search", "2", "84", "95", "44", "60"),          # missing budget
            ("--serach", "2", "84", "95", "44", "60", "bls"),   # typo ran default
        ]
        for args in cases:
            with self.subTest(args=args):
                result = self.run_probe(*args)
                self.assertNotEqual(result.returncode, 0)
                self.assertEqual(result.stdout, "")


if __name__ == "__main__":
    unittest.main()
