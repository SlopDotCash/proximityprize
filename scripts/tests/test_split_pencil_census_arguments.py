"""Argument-validation tests for probe_split_pencil_census_char0.py.

The exact re-verification works in Z[x]/(x^(n/2) + 1), which is Z[zeta_n]
only when n is a power of two.  For n=18, m=3 the census reported 364
split-pencil triples where direct enumeration over mu_18 finds 604: true
pencils were rejected by the too-strong ring equality.  An m with 3m > n
cannot form three disjoint m-subsets and reported an empty census, and a
missing m printed nothing at all.  Such invocations must be refused.
"""
from pathlib import Path
import subprocess
import sys
import unittest

PROBE = (Path(__file__).resolve().parents[1] / "probes"
         / "probe_split_pencil_census_char0.py")


class SplitPencilCensusArguments(unittest.TestCase):
    def run_probe(self, *args):
        return subprocess.run([sys.executable, str(PROBE), *args],
                              capture_output=True, text=True, timeout=60)

    def test_valid_census_runs(self):
        result = self.run_probe("16", "3")
        self.assertEqual(result.returncode, 0, result.stderr)
        self.assertIn("n=16 m=3", result.stdout)
        self.assertIn("split-pencil triples=36", result.stdout)

    def test_invalid_domains_refused_without_output(self):
        cases = [
            ("18", "3"),    # not a power of two; census undercounts
            ("12", "3"),
            ("16", "6"),    # 3m > n: three disjoint 6-subsets do not fit
            ("16", "0"),
            ("16", "-1"),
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
