#!/usr/bin/env python3
"""The consolidation check must refuse abbreviated option spellings.

argparse accepts any unambiguous prefix by default, so a truncated
``--require`` silently enabled the ancestor check instead of refusing
the mistyped command line.
"""
import subprocess
import sys
import unittest
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
SCRIPT = ROOT / "scripts/integration/check_consolidation.py"


class CheckConsolidationAbbrevArguments(unittest.TestCase):
    def run_script(self, *args):
        return subprocess.run(
            [sys.executable, str(SCRIPT), *args],
            capture_output=True, text=True, timeout=60, cwd=ROOT,
        )

    def test_abbreviated_option_refused_before_checking(self):
        for abbreviated in ("--require", "--require-anc", "--r"):
            with self.subTest(abbreviated=abbreviated):
                result = self.run_script(abbreviated)
                self.assertEqual(result.returncode, 2,
                                 result.stdout + result.stderr)
                self.assertNotIn("canonical_modules", result.stdout)

    def test_exact_option_still_accepted(self):
        result = self.run_script("--help")
        self.assertEqual(result.returncode, 0,
                         result.stdout + result.stderr)
        self.assertIn("--require-ancestor", result.stdout)


if __name__ == "__main__":
    unittest.main()
