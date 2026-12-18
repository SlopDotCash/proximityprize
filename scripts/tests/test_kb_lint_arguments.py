"""Refuse abbreviated arguments to scripts/kb/lint.py."""

import subprocess
import sys
import unittest
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
SCRIPT = ROOT / "scripts/kb/lint.py"


class KbLintArguments(unittest.TestCase):
    def run_script(self, *args):
        return subprocess.run(
            [sys.executable, str(SCRIPT), *args],
            capture_output=True, text=True, timeout=120, cwd=ROOT,
        )

    def test_abbreviated_options_refused(self):
        # --strict/--ref/--use must not be silently accepted as
        # --strict-cited-pages/--references-json/--use-generated-indexes
        # (argparse's default allow_abbrev=True).
        for args in (("--strict",), ("--ref", "x.json"), ("--use",),
                     ("--cit", "x.json"), ("--strict-cited",)):
            with self.subTest(args=args):
                result = self.run_script(*args)
                self.assertEqual(result.returncode, 2)
                self.assertIn("usage:", result.stderr)

    def test_help_still_works(self):
        for flag in ("--help", "-h"):
            with self.subTest(flag=flag):
                result = self.run_script(flag)
                self.assertEqual(result.returncode, 0, result.stderr)
                self.assertIn("--strict-cited-pages", result.stdout)


if __name__ == "__main__":
    unittest.main()
