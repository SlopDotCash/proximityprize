"""Argument-validation tests for probe_dqr4_adjoining_twist_discrepancy.py.

The levels are dyadic steps mu_n < mu_2n in F_p.  A composite --primes
entry (91), a prime with v2(p - 1) < 2 (103), or --max-n below the first
level each printed the abstract falsifier and an empty table header with
exit 0, indistinguishable from a completed diagnostic with no levels.
Such invocations must be refused before anything is printed.
"""
from pathlib import Path
import subprocess
import sys
import unittest

PROBE = (Path(__file__).resolve().parents[1] / "probes"
         / "probe_dqr4_adjoining_twist_discrepancy.py")


class Dqr4DiscrepancyArguments(unittest.TestCase):
    def run_probe(self, *args):
        return subprocess.run([sys.executable, str(PROBE), *args],
                              capture_output=True, text=True, timeout=60)

    def test_valid_prime_runs(self):
        result = self.run_probe("--primes", "257", "--max-n", "2")
        self.assertEqual(result.returncode, 0, result.stderr)
        self.assertIn("p=257", result.stdout)
        self.assertIn("summary levels=1", result.stdout)

    def test_invalid_domains_refused_without_output(self):
        cases = [
            ("--primes", "91", "--max-n", "16"),    # composite
            ("--primes", "103", "--max-n", "16"),   # v2(p - 1) = 1, no level
            ("--primes", "257", "--max-n", "1"),
            ("--primes", "257", "--max-n", "0"),
            ("--primes", "257", "91", "--max-n", "2"),
        ]
        for args in cases:
            with self.subTest(args=args):
                result = self.run_probe(*args)
                self.assertNotEqual(result.returncode, 0)
                self.assertEqual(result.stdout, "")


if __name__ == "__main__":
    unittest.main()
