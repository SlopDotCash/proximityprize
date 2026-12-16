"""Regression tests: --max-exponent reads plain decimal digits only."""

import subprocess
import sys
import unittest
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
PROBE = ROOT / "scripts/probes/probe_dyadic_ternary_norm.py"


class DyadicTernaryIntSpelling(unittest.TestCase):
    def run_probe(self, *args):
        return subprocess.run(
            [sys.executable, str(PROBE), *args],
            capture_output=True, text=True, timeout=60,
        )

    def test_non_plain_spellings_are_refused(self):
        for spelling in ("+1", "0_1", " 1", "١"):
            with self.subTest(spelling=spelling):
                result = self.run_probe("--max-exponent", spelling)
                self.assertEqual(result.returncode, 2, result.stderr)
                self.assertIn("invalid plain integer", result.stderr)

    def test_plain_spelling_still_parses(self):
        result = self.run_probe("--max-exponent", "1")
        self.assertEqual(result.returncode, 2, result.stderr)
        self.assertIn("--max-exponent must be at least 2", result.stderr)


if __name__ == "__main__":
    unittest.main()
