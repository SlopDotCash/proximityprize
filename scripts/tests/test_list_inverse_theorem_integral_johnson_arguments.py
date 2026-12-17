"""Argument validation for the list inverse theorem integral johnson probe.

The probe takes no arguments but ignored any that were given: a typo'd flag
ran the full probe and printed its verdict as if the requested run had
happened.
"""

import subprocess
import sys
import unittest
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
PROBE = ROOT / "scripts/probes/list_inverse_theorem/integral_johnson.py"


class ListInverseTheoremIntegralJohnsonArguments(unittest.TestCase):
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
        self.assertIn('n=32 k=2 (rate 1/16) t=6 (r=4): integral Johnson allows L <=', result.stdout)


if __name__ == "__main__":
    unittest.main()
