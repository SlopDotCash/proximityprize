"""Regression tests: integer options read plain decimal digits only."""

import subprocess
import sys
import unittest
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
PROBE = ROOT / "scripts/probes/probe_rate_quarter_support3_hillclimb.py"


class Support3HillclimbIntSpelling(unittest.TestCase):
    def run_probe(self, *args):
        return subprocess.run(
            [sys.executable, str(PROBE), *args],
            capture_output=True, text=True, timeout=60,
        )

    def test_non_plain_spellings_are_refused(self):
        for spelling in ("+0", "0_0", " 0", "٠"):
            with self.subTest(spelling=spelling):
                result = self.run_probe("--restarts", spelling)
                self.assertEqual(result.returncode, 2, result.stderr)
                self.assertIn("invalid plain integer", result.stderr)
        for option in ("--steps", "--seed"):
            result = self.run_probe(option, "+1")
            self.assertEqual(result.returncode, 2, result.stderr)
            self.assertIn("invalid plain integer", result.stderr)

    def test_plain_spelling_still_parses(self):
        result = self.run_probe("--restarts", "0")
        self.assertEqual(result.returncode, 2, result.stderr)
        self.assertIn("--restarts must be positive", result.stderr)


if __name__ == "__main__":
    unittest.main()
