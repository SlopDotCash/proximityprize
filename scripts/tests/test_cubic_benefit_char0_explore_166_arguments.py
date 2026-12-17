"""Argument validation for the cubic benefit char0 explore 166 probe.

The probe takes no arguments but ignored any that were given: a typo'd flag
ran the full probe and printed its verdict as if the requested run had
happened.
"""

import subprocess
import sys
import unittest
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
PROBE = ROOT / "scripts/probes/cubic_benefit_char0/explore_166.py"


class CubicBenefitChar0Explore166Arguments(unittest.TestCase):
    def run_probe(self, *args):
        return subprocess.run(
            [sys.executable, str(PROBE), *args],
            capture_output=True, text=True, timeout=120,
            cwd=PROBE.parent,
        )

    def test_unknown_arguments_refused(self):
        for args in [("--bogus",), ("extra",)]:
            with self.subTest(args=args):
                result = self.run_probe(*args)
                self.assertNotEqual(result.returncode, 0, result.stdout)
                self.assertIn("usage:", result.stderr)
                self.assertNotIn("Traceback", result.stderr)
                self.assertEqual(result.stdout, "")

    def test_valid_run_still_works(self):
        result = self.run_probe()
        self.assertEqual(result.returncode, 0, result.stderr)
        # The last digits from numpy.roots depend on the LAPACK build.
        # Still require the specified root and its exact order-test outcome.
        roots = [
            complex(line.removesuffix(" order None"))
            for line in result.stdout.splitlines()
            if line.endswith(" order None")
        ]
        expected = 0.5877180185970319 - 0.8090658382458069j
        self.assertTrue(any(abs(root - expected) < 1e-12 for root in roots), roots)


if __name__ == "__main__":
    unittest.main()
