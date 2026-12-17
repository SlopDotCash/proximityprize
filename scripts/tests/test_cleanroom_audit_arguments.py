"""Argument validation for proximity_prize_cleanroom_audit.py.

argparse accepts any unambiguous long-option prefix by default, so
truncated spellings such as --man, --time or --dry were silently
taken as --manifest/--timeout/--dry-run and the clean-room audit ran
against a manifest/timeout the caller did not spell out.
"""

import subprocess
import sys
import unittest
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
SCRIPT = ROOT / "scripts/proximity_prize_cleanroom_audit.py"


class CleanroomAuditArguments(unittest.TestCase):
    def test_abbreviated_long_options_refused(self):
        for args in [("--man", "manifest.json"), ("--time", "5"),
                     ("--dry",), ("--m", "manifest.json")]:
            with self.subTest(args=args):
                result = subprocess.run(
                    [sys.executable, "-S", str(SCRIPT), *args],
                    capture_output=True, text=True, timeout=30)
                self.assertNotEqual(result.returncode, 0, result.stderr)
                self.assertIn("unrecognized arguments", result.stderr)
                self.assertEqual(result.stdout, "")
                self.assertNotIn("Traceback", result.stderr)


if __name__ == "__main__":
    unittest.main()
