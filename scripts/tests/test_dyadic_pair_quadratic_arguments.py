"""Argument-validation tests for probe_dyadic_pair_quadratic_collinearity.py.

The census is over the dyadic domain mu_n in F_p.  When n does not divide
p - 1 the exponent (p - 1) // n truncates, and when the generator yields a
root of smaller order the domain repeats points; either way the probe used
to print a confident histogram for a repeated multiset labelled with the
requested n (e.g. p=97, n=10).  Such invocations must be refused.
"""
from pathlib import Path
import subprocess
import sys
import unittest

PROBE = (Path(__file__).resolve().parents[1] / "probes"
         / "probe_dyadic_pair_quadratic_collinearity.py")


class DyadicPairQuadraticArguments(unittest.TestCase):
    def run_probe(self, *args):
        return subprocess.run([sys.executable, str(PROBE), *args],
                              capture_output=True, text=True, timeout=60)

    def test_valid_domain_runs(self):
        result = self.run_probe("97", "16", "5")
        self.assertEqual(result.returncode, 0, result.stderr)
        self.assertIn("p=97 n=16", result.stdout)

    def test_invalid_domains_refused_without_output(self):
        cases = [
            ("97", "10", "5"),    # not dyadic; 10 does not divide 96
            ("97", "64", "5"),    # dyadic but 64 does not divide 96
            ("91", "16", "5"),    # composite modulus
            ("97", "16", "1"),    # zeta = 1, domain is one repeated point
            ("97", "16", "0"),
            ("97", "1", "5"),
            ("97", "0", "5"),
            ("2", "2", "1"),
        ]
        for args in cases:
            with self.subTest(args=args):
                result = self.run_probe(*args)
                self.assertNotEqual(result.returncode, 0)
                self.assertEqual(result.stdout, "")


if __name__ == "__main__":
    unittest.main()
