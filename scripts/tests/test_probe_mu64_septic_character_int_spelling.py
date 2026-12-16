"""Regression tests: integer options read plain decimal digits only."""

import subprocess
import sys
import unittest
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
PROBE = ROOT / "scripts/probes/probe_mu64_septic_character.py"


class Mu64SepticCharacterIntSpelling(unittest.TestCase):
    def run_probe(self, *args):
        return subprocess.run(
            [sys.executable, str(PROBE), *args],
            capture_output=True, text=True, timeout=60,
        )

    def test_non_plain_spellings_are_refused(self):
        for args in (("--workers", "1_0"), ("--workers", "+1"),
                     ("--degree", "٧"), ("--anchor", "1_0", "2")):
            with self.subTest(args=args):
                result = self.run_probe(*args)
                self.assertEqual(result.returncode, 2)
                self.assertIn("invalid plain integer", result.stderr)

    def test_plain_spelling_still_parses(self):
        result = self.run_probe("--workers", "0")
        self.assertEqual(result.returncode, 2)
        self.assertIn("must be positive", result.stderr)


if __name__ == "__main__":
    unittest.main()
