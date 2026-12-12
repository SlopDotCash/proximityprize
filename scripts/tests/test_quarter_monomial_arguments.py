"""Argument validation for the quarter-monomial mu128/mu256 census.

--jobs 0 or negative reached multiprocessing.Pool (after the
cyclic control) and tracebacked; the flint-backed sibling import at
module top also blocked argument handling where flint is absent.
"""

import subprocess
import sys
import unittest
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
PROBE = ROOT / "scripts/probes/probe_quarter_monomial_mu128_mu256.py"


class QuarterMonomialArguments(unittest.TestCase):
    def assert_refused(self, *args):
        result = subprocess.run([sys.executable, "-S", str(PROBE), *args],
                                capture_output=True, text=True, timeout=30)
        self.assertNotEqual(result.returncode, 0, f"args={args}")
        self.assertEqual(result.stdout, "", f"args={args}")
        self.assertNotIn("Traceback", result.stderr, f"args={args}")

    def test_bad_jobs_refused_before_census(self):
        for args in [("--jobs", "0"), ("--jobs", "-2")]:
            with self.subTest(args=args):
                self.assert_refused(*args)


if __name__ == "__main__":
    unittest.main()
