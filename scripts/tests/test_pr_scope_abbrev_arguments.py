#!/usr/bin/env python3
"""pr-scope must refuse abbreviated option spellings.

argparse accepts any unambiguous prefix by default, so a truncated
``--ba`` or ``--b`` silently selected ``--base`` and reported (or, with
``restore-generated``, restored against) that base instead of refusing
the mistyped command line.
"""
import subprocess
import sys
import unittest
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
SCRIPT = ROOT / "scripts/pr-scope.py"


class PrScopeAbbrevArguments(unittest.TestCase):
    def run_script(self, *args):
        return subprocess.run(
            [sys.executable, str(SCRIPT), *args],
            capture_output=True, text=True, timeout=60, cwd=ROOT,
        )

    def test_abbreviated_base_refused_before_checking(self):
        for abbreviated in ("--bas", "--ba", "--b"):
            with self.subTest(abbreviated=abbreviated):
                result = self.run_script("files", abbreviated, "HEAD")
                self.assertEqual(result.returncode, 2,
                                 result.stdout + result.stderr)
                self.assertIn("unrecognized arguments", result.stderr)

    def test_exact_base_still_accepted(self):
        # A nonexistent exact base reaches the base check (exit 1 with
        # its message), proving the exact spelling still parses.
        result = self.run_script(
            "files", "--base", "definitely-not-a-ref-xyz")
        self.assertEqual(result.returncode, 1,
                         result.stdout + result.stderr)
        self.assertIn("does not exist", result.stderr)
        self.assertNotIn("unrecognized arguments", result.stderr)


if __name__ == "__main__":
    unittest.main()
