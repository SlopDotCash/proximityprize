"""Argument validation for the tangent-caps certificate probe.

Abbreviated long options used to be accepted silently: ``--bas``
meant ``--baseline`` (replaying the unclipped profiles instead of
the clipped ones) and ``--hel`` meant ``--help``.
"""

import subprocess
import sys
import unittest
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
PROBE = ROOT / "scripts/probes/fourth_order_lists/tangent_caps.py"


class TangentCapsArguments(unittest.TestCase):
    def test_abbreviated_arguments_refused(self):
        for args in [("--bas",), ("--b",), ("--hel",)]:
            with self.subTest(args=args):
                result = subprocess.run(
                    [sys.executable, str(PROBE), *args],
                    capture_output=True, text=True, timeout=120,
                    cwd=PROBE.parent)
                self.assertEqual(result.returncode, 2, f"args={args}")
                self.assertEqual(result.stdout, "", f"args={args}")
                self.assertIn("unrecognized arguments", result.stderr)

    def test_help_still_works(self):
        result = subprocess.run(
            [sys.executable, str(PROBE), "--help"],
            capture_output=True, text=True, timeout=120,
            cwd=PROBE.parent)
        self.assertEqual(result.returncode, 0)
        self.assertIn("--baseline", result.stdout)


if __name__ == "__main__":
    unittest.main()
