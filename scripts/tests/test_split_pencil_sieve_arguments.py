"""Argument-validation tests for probe_split_pencil_two_adic_sieve.py.

The valuation formula is the 2-adic potential only for n = 2^L.  For
n=18, m=3 the sieve reported 253 passing triples of which 10 exact, where
mu_18 has 604 split-pencil triples.  An m with 3m > n cannot form three
disjoint m-subsets, and a missing m printed nothing.  Such invocations
must be refused.
"""
from pathlib import Path
import subprocess
import sys
import unittest

PROBE = (Path(__file__).resolve().parents[1] / "probes"
         / "probe_split_pencil_two_adic_sieve.py")


class SplitPencilSieveArguments(unittest.TestCase):
    def run_probe(self, *args):
        return subprocess.run([sys.executable, str(PROBE), *args],
                              capture_output=True, text=True, timeout=60,
                              cwd=PROBE.parent)

    def test_valid_sieve_runs(self):
        result = self.run_probe("8", "2")
        self.assertEqual(result.returncode, 0, result.stderr)
        self.assertIn("n=8 m=2", result.stdout)
        self.assertIn("exact split pencils=30", result.stdout)

    def test_invalid_domains_refused_without_output(self):
        cases = [
            ("18", "3"),    # not a power of two; sieve counts are meaningless
            ("12", "3"),
            ("16", "6"),    # 3m > n
            ("16", "0"),
            ("16",),        # no m: used to print nothing, exit 0
            ("2", "1"),
        ]
        for args in cases:
            with self.subTest(args=args):
                result = self.run_probe(*args)
                self.assertNotEqual(result.returncode, 0)
                self.assertEqual(result.stdout, "")


if __name__ == "__main__":
    unittest.main()
