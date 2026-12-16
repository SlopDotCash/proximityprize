"""Regression tests: integer arguments read plain decimal digits only."""

import subprocess
import sys
import unittest
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
PROBE = ROOT / "scripts/probes/probe_subset_locator_projective_lines.py"


class SubsetLocatorProjectiveIntSpelling(unittest.TestCase):
    def run_probe(self, *args):
        return subprocess.run(
            [sys.executable, str(PROBE), *args],
            capture_output=True, text=True, timeout=60,
        )

    def test_non_plain_spellings_are_refused(self):
        for spelling in ("+97", "9_7", " 97", "٩٧"):
            with self.subTest(spelling=spelling):
                result = self.run_probe(spelling, "16", "5")
                self.assertEqual(result.returncode, 2, result.stderr)
                self.assertIn("invalid plain integer", result.stderr)
        for args in (("97", "+16", "5"), ("97", "16", "+5"),
                     ("97", "16", "5", "--trials", "+1"),
                     ("97", "16", "5", "--seed", "+1")):
            result = self.run_probe(*args)
            self.assertEqual(result.returncode, 2, result.stderr)
            self.assertIn("invalid plain integer", result.stderr)

    def test_plain_spelling_still_parses(self):
        result = self.run_probe("97", "16", "5", "--trials", "1")
        self.assertEqual(result.returncode, 0, result.stderr)
        self.assertIn("final_best_line=", result.stdout)


if __name__ == "__main__":
    unittest.main()
