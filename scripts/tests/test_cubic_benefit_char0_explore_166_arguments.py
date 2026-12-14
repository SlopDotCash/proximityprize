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
        # NumPy's eigensolver can permute the roots and round the last
        # few digits differently across LAPACK implementations.
        roots = []
        for line in result.stdout.splitlines():
            if " order " in line:
                value, order = line.split(" order ", 1)
                self.assertEqual(order, "None")
                roots.append(complex(value))
        expected = [
            -0.9299745768889331 - 0.36762383810118815j,
            0.4212651318511626 + 0.9069375329571624j,
            0.5877180185970319 - 0.8090658382458069j,
        ]
        self.assertEqual(len(roots), len(expected))
        for actual, target in zip(sorted(roots, key=lambda z: z.real), expected):
            self.assertLess(abs(actual - target), 1e-12, (actual, target))


if __name__ == "__main__":
    unittest.main()
