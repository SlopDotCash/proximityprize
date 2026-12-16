"""Regression tests: mu64 septic integer options read plain decimal digits only."""
import subprocess
import sys
import unittest
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
PROBE = ROOT / "scripts/probes/probe_mu64_septic_character.py"


class Mu64SepticIntSpelling(unittest.TestCase):
    def run_probe(self, *args):
        return subprocess.run(
            [sys.executable, str(PROBE), *args],
            capture_output=True, text=True, timeout=60,
        )

    def test_non_plain_spellings_are_refused(self):
        cases = [
            ("--workers", "+4"), ("--workers", "1_0"),
            ("--workers", " 4"), ("--workers", "٤"),
            ("--degree", "+7"), ("--minimum-fiber", "٧"),
            ("--anchor", "+1", "2"),
        ]
        for args in cases:
            with self.subTest(args=args):
                result = self.run_probe(*args)
                self.assertEqual(result.returncode, 2, result.stderr)
                self.assertIn("invalid plain integer", result.stderr)

    def test_plain_spelling_still_parses(self):
        result = self.run_probe("--workers", "0")
        self.assertEqual(result.returncode, 2, result.stderr)
        self.assertIn("--workers must be positive", result.stderr)


if __name__ == "__main__":
    unittest.main()
