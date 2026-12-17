"""Argument validation for the p1mcahalf check-septic probe.

The probe takes no arguments but ignored any that were given: a typo'd flag
ran the full construction-count check and printed its verdict as if the
requested run had happened.
"""

import subprocess
import sys
import unittest
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
PROBE = ROOT / "scripts/probes/audits_2026_11_28/p1mcahalf/check_septic.py"


class P1mcaHalfCheckSepticArguments(unittest.TestCase):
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
        self.assertIn("class table OK", result.stdout)
        self.assertIn("roots 67108862", result.stdout)
        self.assertIn("labels 1073741825", result.stdout)
        self.assertIn("all construction counts OK", result.stdout)


if __name__ == "__main__":
    unittest.main()
