"""Refuse a duplicate --strict flag to check-pr-title.py.

Plain argparse ``store_true`` accepts ``--strict --strict`` silently,
so a doubled spelling (often a mistyped second flag) ran as if it
were spelled once instead of refusing the ambiguous command line.
"""

import subprocess
import sys
import unittest
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
SCRIPT = ROOT / "scripts/check-pr-title.py"


class CheckPrTitleDuplicateStrict(unittest.TestCase):
    def run_script(self, *args):
        return subprocess.run(
            [sys.executable, str(SCRIPT), *args],
            capture_output=True, text=True, timeout=120, cwd=ROOT,
        )

    def test_duplicate_strict_refused(self):
        result = self.run_script("--strict", "--strict", "fix: a valid subject")
        self.assertEqual(result.returncode, 2, result.stdout + result.stderr)
        self.assertIn("may only be given once", result.stderr)

    def test_single_strict_still_works(self):
        result = self.run_script("--strict", "fix: a valid subject")
        self.assertEqual(result.returncode, 0, result.stderr)
        result = self.run_script("--strict", "not a title")
        self.assertEqual(result.returncode, 1)
        result = self.run_script("fix: a valid subject")
        self.assertEqual(result.returncode, 0, result.stderr)


if __name__ == "__main__":
    unittest.main()
