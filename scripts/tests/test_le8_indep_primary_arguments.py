"""Argument validation for the le8 indep-primary probe.

The probe takes no arguments but ignored any that were given: a typo'd flag
ran the full independent check and printed its verdict as if the requested
run had happened.
"""

import subprocess
import sys
import unittest
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
PROBE = ROOT / "scripts/probes/audits_2026_11_28/le8/tools/indep_primary.py"


class Le8IndepPrimaryArguments(unittest.TestCase):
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
            "P1 (273/800) t 366414398 errors 707327426 primary order 9 "
            "surplus 2087087960 total jet degree b 24",
            result.stdout,
        )
        self.assertIn(
            "P2 (679/2000) t 364535350 errors 709206474 primary order 10 "
            "surplus 1449554570 total jet degree b 27",
            result.stdout,
        )


if __name__ == "__main__":
    unittest.main()
