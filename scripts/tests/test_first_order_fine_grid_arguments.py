"""Argument-validation tests for probe_first_order_fine_grid.py --search.

The certificates are at the prize rates, where k = N/den exactly and
rho = k/N.  den=3 paired k=1365 with rho=1/3 and still printed a bound;
reversed ranges scanned nothing and exited 0 (or reported "no certificate
in the scanned range" for a reversed multiplicity range); and a malformed
--search fell through to the full default verification.  Such invocations
must be refused.
"""
from pathlib import Path
import subprocess
import sys
import unittest

PROBE = (Path(__file__).resolve().parents[1] / "probes"
         / "probe_first_order_fine_grid.py")


class FirstOrderFineGridArguments(unittest.TestCase):
    def run_probe(self, *args):
        return subprocess.run([sys.executable, str(PROBE), *args],
                              capture_output=True, text=True, timeout=60)

    def test_valid_search_runs(self):
        result = self.run_probe("--search", "2", "2834", "2834",
                                "100", "104", "4")
        self.assertEqual(result.returncode, 0, result.stderr)
        self.assertIn("A = 2834: radius 1262/4096", result.stdout)

    def test_invalid_searches_refused_without_output(self):
        cases = [
            ("--search", "3", "2834", "2834", "100", "104", "4"),  # k != rho*N
            ("--search", "2", "2834", "2827", "100", "900", "4"),  # reversed A
            ("--search", "2", "2834", "2834", "900", "100", "4"),  # reversed m
            ("--search", "2", "2834", "2834", "100", "104", "0"),
            ("--search", "2", "2048", "2834", "100", "104", "4"),  # A <= k
            ("--search", "2", "2834", "4097", "100", "104", "4"),  # A > N
            ("--search", "2", "2834"),                             # truncated
            ("--serach", "2", "2834", "2834", "100", "104", "4"),  # typo
        ]
        for args in cases:
            with self.subTest(args=args):
                result = self.run_probe(*args)
                self.assertNotEqual(result.returncode, 0)
                self.assertEqual(result.stdout, "")


if __name__ == "__main__":
    unittest.main()
