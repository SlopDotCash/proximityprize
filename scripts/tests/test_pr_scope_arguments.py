"""Argument validation for pr-scope.py.

argparse accepts any unambiguous long-option prefix by default, so a
truncated --ba was silently taken as --base and the scope was reported
against a base the caller did not spell out.
"""

import subprocess
import sys
import unittest
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
SCRIPT = ROOT / "scripts/pr-scope.py"


class PrScopeArguments(unittest.TestCase):
    def test_abbreviated_long_options_refused(self):
        for args in [("files", "--ba", "origin/main"),
                     ("files", "--b", "origin/main")]:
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
