"""Regression: pr-scope.py refuses abbreviated long options."""
import subprocess
import sys
import unittest
from pathlib import Path

SCRIPT = Path(__file__).resolve().parents[1] / "pr-scope.py"


class AbbreviatedOptions(unittest.TestCase):
    def test_abbreviated_base_refused(self):
        for flag in ("--bas", "--ba", "--b"):
            with self.subTest(flag=flag):
                result = subprocess.run(
                    [sys.executable, str(SCRIPT), "files", flag, "origin/main"],
                    capture_output=True, text=True)
                self.assertEqual(result.returncode, 2)
                self.assertIn("unrecognized arguments", result.stderr)
                self.assertEqual(result.stdout, "")


if __name__ == "__main__":
    unittest.main()
