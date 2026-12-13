"""Argument validation for the p2e8x indep-eighth probe.

The probe takes no arguments but ignored any that were given: a typo'd flag
ran the full independent check and printed its verdict as if the requested
run had happened.
"""

import subprocess
import sys
import unittest
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
PROBE = ROOT / "scripts/probes/audits_2026_11_28/p2e8x_tools/indep_eighth.py"


class P2e8xIndepEighthArguments(unittest.TestCase):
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
            "t 402653185 d 134217727 t^2>nd True t^2-nd 18014400388530177",
            result.stdout,
        )
        self.assertIn(
            "worst part: W 1879048201 cap 20607075 total 2145721437",
            result.stdout,
        )


if __name__ == "__main__":
    unittest.main()
