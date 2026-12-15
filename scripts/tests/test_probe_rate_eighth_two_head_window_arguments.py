"""Refuse abbreviated --help in the rate-eighth two-head window probe."""

import subprocess
import sys
import unittest
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
PROBE = ROOT / "scripts/probes/probe_rate_eighth_two_head_window.py"


class TestProbeRateEighthTwoHeadWindowArguments(unittest.TestCase):
    def test_abbreviated_help_refused(self):
        for args in [("--he",), ("--h",)]:
            with self.subTest(args=args):
                result = subprocess.run(
                    [sys.executable, str(PROBE), *args],
                    capture_output=True, text=True, timeout=60, cwd=PROBE.parent,
                )
                self.assertNotEqual(result.returncode, 0, f"args={args}")
                self.assertEqual(result.stdout, "", f"args={args}")
                self.assertNotIn("Traceback", result.stderr, f"args={args}")
                self.assertIn("unrecognized arguments", result.stderr, f"args={args}")


if __name__ == "__main__":
    unittest.main()
