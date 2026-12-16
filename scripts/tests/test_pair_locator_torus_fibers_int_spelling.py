"""Regression tests: integer arguments read plain decimal digits only."""

import subprocess
import sys
import unittest
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
PROBE = ROOT / "scripts/probes/probe_pair_locator_torus_fibers.py"


class PairLocatorTorusFibersIntSpelling(unittest.TestCase):
    def run_probe(self, *args):
        return subprocess.run(
            [sys.executable, str(PROBE), *args],
            capture_output=True, text=True, timeout=60, cwd=PROBE.parent,
        )

    def test_non_plain_spellings_are_refused(self):
        for spelling in ("+4", "0_4", " 4", "٤"):
            with self.subTest(spelling=spelling):
                result = self.run_probe(spelling, "12", "2", "--trials", "1")
                self.assertEqual(result.returncode, 2, result.stderr)
                self.assertIn("invalid plain integer", result.stderr)

    def test_plain_spelling_still_parses(self):
        result = self.run_probe("4", "12", "2", "--trials", "1")
        self.assertEqual(result.returncode, 2, result.stderr)
        self.assertIn("p must be prime", result.stderr)


if __name__ == "__main__":
    unittest.main()
