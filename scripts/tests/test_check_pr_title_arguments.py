"""Refuse abbreviated arguments to check-pr-title.py."""

import subprocess
import sys
import unittest
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
SCRIPT = ROOT / "scripts/check-pr-title.py"


class CheckPrTitleArguments(unittest.TestCase):
    def run_script(self, *args):
        return subprocess.run(
            [sys.executable, str(SCRIPT), *args],
            capture_output=True, text=True, timeout=120, cwd=ROOT,
        )

    def test_abbreviated_strict_refused(self):
        # --s/--st/--str/--stri must not be silently accepted as
        # --strict (argparse's default allow_abbrev=True).
        for flag in ("--s", "--st", "--str", "--stri", "--stric"):
            with self.subTest(flag=flag):
                result = self.run_script(flag, "fix: a valid subject")
                self.assertEqual(result.returncode, 2)
                self.assertEqual(result.stdout, "")
                self.assertIn("usage:", result.stderr)

    def test_strict_and_help_still_work(self):
        result = self.run_script("--strict", "fix: a valid subject")
        self.assertEqual(result.returncode, 0, result.stderr)
        result = self.run_script("--strict", "not a title")
        self.assertEqual(result.returncode, 1)
        for flag in ("--help", "-h"):
            with self.subTest(flag=flag):
                result = self.run_script(flag)
                self.assertEqual(result.returncode, 0, result.stderr)
                self.assertIn("usage:", result.stdout)


if __name__ == "__main__":
    unittest.main()
