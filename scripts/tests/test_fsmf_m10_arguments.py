"""Argument validation for the FSMF m=10 three-line probe.

Accepted forms: no arguments (witness + sampled census) or --full
(complete census).  An unknown argument such as the typo --ful was
silently ignored and the sampled census ran instead, so a caller who
asked for the complete census got a lower-bound check with no warning
that --full never took effect.
"""

import subprocess
import sys
import unittest
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
PROBE = ROOT / "scripts/probes/probe_fsmf_predecessor_m10_threeline.py"


class FsmfM10Arguments(unittest.TestCase):
    def test_unknown_arguments_refused(self):
        for args in [("--ful",), ("--bogus",), ("--full", "--bogus")]:
            with self.subTest(args=args):
                result = subprocess.run(
                    [sys.executable, str(PROBE), *args],
                    capture_output=True, text=True, timeout=30,
                )
                self.assertEqual(result.returncode, 2, f"args={args}")
                self.assertIn("usage:", result.stderr)
                self.assertNotIn("witness-level", result.stdout)

    def test_help_is_accepted(self):
        for args in [("--help",), ("-h",)]:
            with self.subTest(args=args):
                result = subprocess.run(
                    [sys.executable, str(PROBE), *args],
                    capture_output=True, text=True, timeout=30,
                )
                self.assertEqual(result.returncode, 0, f"args={args}")
                self.assertIn("usage:", result.stdout)
                self.assertIn("--full", result.stdout)
                self.assertNotIn("witness-level", result.stdout)


if __name__ == "__main__":
    unittest.main()
