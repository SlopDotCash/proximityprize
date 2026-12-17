"""Argument validation for the l16 indep-lower probe.

The probe takes no arguments but ignored any that were given: a typo'd flag
ran the full independent check and printed its verdict as if the requested
run had happened.
"""

import subprocess
import sys
import unittest
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
PROBE = ROOT / "scripts/probes/audits_2026_11_28/l16/mine/indep_lower.py"


class L16IndepLowerArguments(unittest.TestCase):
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
        self.assertIn(
            "t = 253939942  n-t = 819801882  P = 2285459478  b = 34  L = 82595524",
            result.stdout,
        )
        self.assertIn("primary surplus N(9t,4) - n C(9,4) =", result.stdout)
        self.assertIn("site-adapted least smooth surpluses:", result.stdout)
        self.assertNotIn("FAIL:", result.stdout)


if __name__ == "__main__":
    unittest.main()
