"""Regression tests: --limit reads plain decimal digits only."""

import subprocess
import sys
import unittest
from pathlib import Path

SCRIPT = (
    Path(__file__).resolve().parents[1]
    / "integration"
    / "audit_public_declarations.py"
)


class LimitIntSpellingTests(unittest.TestCase):
    def run_cli(self, *args):
        return subprocess.run(
            [sys.executable, str(SCRIPT), *args],
            capture_output=True, text=True, check=False,
        )

    def test_non_plain_limit_spellings_are_refused(self):
        for spelling in ("1_0", "+5", " 5", "٥"):
            with self.subTest(spelling=spelling):
                result = self.run_cli("--limit", spelling)
                self.assertEqual(result.returncode, 2)
                self.assertIn("invalid plain integer value", result.stderr)

    def test_plain_limit_still_parses(self):
        # 0 parses as a plain integer, then hits the positive check.
        result = self.run_cli("--limit", "0")
        self.assertEqual(result.returncode, 2)
        self.assertIn("--limit must be positive", result.stderr)


if __name__ == "__main__":
    unittest.main()
