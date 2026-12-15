"""Argument-validation tests for probe_pair_locator_torus_fibers.py.

The fibers are over the order-n subgroup mu_n of F_p with k = n/4.  When n
does not divide p - 1 the exponent (p - 1) // n truncates, and when the
generator yields a root of smaller order the domain repeats points, so the
anchors and petals were drawn from a repeated-point multiset while the
output still claimed the requested n and k (e.g. p=97, n=10 printed
best=1, n=10, k=2).  --trials 0 crashed on the empty best.  All such
invocations must be refused before any trial.
"""
from pathlib import Path
import subprocess
import sys
import unittest

PROBE = (Path(__file__).resolve().parents[1] / "probes"
         / "probe_pair_locator_torus_fibers.py")


class PairLocatorTorusArguments(unittest.TestCase):
    def run_probe(self, *args):
        return subprocess.run([sys.executable, str(PROBE), *args],
                              capture_output=True, text=True, timeout=60)

    def test_valid_domain_runs(self):
        result = self.run_probe("97", "16", "5", "--trials", "2")
        self.assertEqual(result.returncode, 0, result.stderr)
        self.assertIn("final_best=", result.stdout)

    def test_invalid_domains_refused_without_output(self):
        cases = [
            ("97", "10", "5"),                    # k = n/4 not integral
            ("97", "20", "5"),                    # 20 does not divide 96
            ("91", "12", "5"),                    # composite modulus
            ("97", "16", "1"),                    # zeta = 1, repeated point
            ("97", "8", "5"),                     # too short for the petals
            ("97", "16", "5", "--trials", "0"),
            ("97", "16", "5", "--trials", "-3"),
        ]
        for args in cases:
            with self.subTest(args=args):
                result = self.run_probe(*args)
                self.assertNotEqual(result.returncode, 0)
                self.assertEqual(result.stdout, "")

    def test_abbreviated_long_options_refused(self):
        cases = [
            ("97", "16", "5", "--tr", "2"),
            ("97", "16", "5", "--tria", "2"),
            ("97", "16", "5", "--se", "1"),
            ("97", "16", "5", "--see", "1"),
        ]
        for args in cases:
            with self.subTest(args=args):
                result = self.run_probe(*args)
                self.assertNotEqual(result.returncode, 0)
                self.assertEqual(result.stdout, "")
                self.assertIn("unrecognized arguments", result.stderr)
                self.assertNotIn("Traceback", result.stderr)


if __name__ == "__main__":
    unittest.main()
