#!/usr/bin/env python3
"""check_prize_contacts must refuse abbreviated option spellings."""
import subprocess
import sys
import unittest
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
PROBE = ROOT / "scripts/integration/check_prize_contacts.py"


class CheckPrizeContactsAbbrevArguments(unittest.TestCase):
    def run_probe(self, *args):
        return subprocess.run([sys.executable, str(PROBE), *args],
                              capture_output=True, text=True, timeout=60, cwd=ROOT)

    def test_abbreviated_pr_refused(self):
        result = self.run_probe(".", "--p", "850")
        self.assertEqual(result.returncode, 2, result.stdout + result.stderr)

    def test_exact_help_still_runs(self):
        result = self.run_probe("--help")
        self.assertEqual(result.returncode, 0, result.stdout + result.stderr)
        self.assertIn("--pr", result.stdout)


if __name__ == "__main__":
    unittest.main()
