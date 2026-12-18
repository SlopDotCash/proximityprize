"""Refuse abbreviated arguments to scripts/kb/regenerate.py."""

import subprocess
import sys
import unittest
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
SCRIPT = ROOT / "scripts/kb/regenerate.py"


class RegenerateArguments(unittest.TestCase):
    def run_script(self, *args):
        return subprocess.run(
            [sys.executable, str(SCRIPT), *args],
            capture_output=True, text=True, timeout=120, cwd=ROOT,
        )

    def test_abbreviated_no_paper_stubs_refused(self):
        # --no/--no-paper must not be silently accepted as
        # --no-paper-stubs (argparse's default allow_abbrev=True):
        # a truncated flag would quietly skip scaffolding.
        for args in (("--no",), ("--no-paper",), ("--no-paper-stub",)):
            with self.subTest(args=args):
                result = self.run_script(*args)
                self.assertEqual(result.returncode, 2)
                self.assertEqual(result.stdout, "")
                self.assertIn("usage:", result.stderr)

    def test_help_still_works(self):
        for flag in ("--help", "-h"):
            with self.subTest(flag=flag):
                result = self.run_script(flag)
                self.assertEqual(result.returncode, 0, result.stderr)
                self.assertIn("usage:", result.stdout)
                self.assertIn("--no-paper-stubs", result.stdout)


if __name__ == "__main__":
    unittest.main()
