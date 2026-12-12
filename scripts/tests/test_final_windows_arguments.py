"""Argument validation for the second-prime final-windows probe.

A typo such as ``--nex`` was ignored and the certified windows ran
instead of the requested ``--next`` negative control, exiting 0.
"""

import subprocess
import sys
import unittest
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
PROBE = ROOT / "scripts/probes/p2_written_floors/final_windows.py"


class FinalWindowsArguments(unittest.TestCase):
    def test_unknown_arguments_refused(self):
        for args in [("--nex",), ("--next", "extra"), ("extra",)]:
            with self.subTest(args=args):
                result = subprocess.run(
                    [sys.executable, str(PROBE), *args],
                    capture_output=True, text=True, timeout=60,
                )
                self.assertEqual(result.returncode, 1, result.stdout)
                self.assertIn("usage: final_windows.py [--next]", result.stderr)
                self.assertNotIn("headCap", result.stdout)


if __name__ == "__main__":
    unittest.main()
