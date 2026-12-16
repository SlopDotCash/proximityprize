"""Regression tests: integer options read plain decimal digits only."""

import subprocess
import sys
import unittest
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
PROBE = ROOT / "scripts/probes/probe_mu256_paired_centers.py"


class Mu256PairedCentersIntSpelling(unittest.TestCase):
    def run_probe(self, *args):
        return subprocess.run(
            [sys.executable, "-S", str(PROBE), *args],
            capture_output=True, text=True, timeout=60, cwd=PROBE.parent,
        )

    def test_non_plain_spellings_are_refused(self):
        for spelling in ("+0", "0_0", " 0", "٠"):
            with self.subTest(spelling=spelling):
                result = self.run_probe("--jobs", spelling)
                self.assertEqual(result.returncode, 2, result.stderr)
                self.assertIn("invalid plain integer", result.stderr)
        result = self.run_probe("--field", "+1")
        self.assertEqual(result.returncode, 2, result.stderr)
        self.assertIn("invalid plain integer", result.stderr)

    def test_plain_spelling_still_parses(self):
        result = self.run_probe("--jobs", "0")
        self.assertEqual(result.returncode, 2, result.stderr)
        self.assertIn("--jobs must be positive", result.stderr)


if __name__ == "__main__":
    unittest.main()
