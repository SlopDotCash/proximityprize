"""Argument-validation tests for probe_subset_locator_torus_fibers.py.

The fibers are over mu_n in F_p at rate 1/4.  When n does not divide p - 1
the exponent (p - 1) // n truncates (p=97, n=20 printed a fiber census for
a domain that is not mu_20), and when the generator yields a root of
smaller order the domain repeats points.  Such invocations must be refused.
"""
from pathlib import Path
import subprocess
import sys
import unittest

PROBE = (Path(__file__).resolve().parents[1] / "probes"
         / "probe_subset_locator_torus_fibers.py")


class SubsetLocatorTorusArguments(unittest.TestCase):
    def run_probe(self, *args):
        return subprocess.run([sys.executable, str(PROBE), *args],
                              capture_output=True, text=True, timeout=60)

    def test_valid_domain_runs(self):
        result = self.run_probe("97", "16", "5", "--trials", "1")
        self.assertEqual(result.returncode, 0, result.stderr)
        self.assertIn("n=16 k=4", result.stdout)
        self.assertIn("final_best=", result.stdout)

    def test_invalid_domains_refused_without_output(self):
        cases = [
            ("97", "20", "5"),     # 20 does not divide 96; no mu_20 in F_97
            ("97", "18", "5"),     # not a multiple of 4
            ("91", "16", "2"),     # composite modulus
            ("97", "16", "8"),     # zeta has order 8, domain repeats points
            ("97", "16", "1"),
            ("97", "16", "0"),
            ("97", "8", "5"),      # petals do not fit disjointly
            ("97", "16", "5", "--trials", "0"),
        ]
        for args in cases:
            with self.subTest(args=args):
                result = self.run_probe(*args)
                self.assertNotEqual(result.returncode, 0)
                self.assertEqual(result.stdout, "")

    def test_abbreviated_long_options_refused(self):
        cases = [
            ("97", "16", "5", "--tr", "1"),
            ("97", "16", "5", "--se", "1"),
            ("97", "16", "5", "--col"),
            ("97", "16", "5", "--id"),
        ]
        for args in cases:
            with self.subTest(args=args):
                result = self.run_probe(*args)
                self.assertNotEqual(result.returncode, 0)
                self.assertIn("unrecognized arguments", result.stderr)
                self.assertEqual(result.stdout, "")
                self.assertNotIn("Traceback", result.stderr)


if __name__ == "__main__":
    unittest.main()
