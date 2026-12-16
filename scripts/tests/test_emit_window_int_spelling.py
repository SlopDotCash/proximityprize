"""Regression tests: integer arguments read plain decimal digits only."""

import subprocess
import sys
import unittest
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
PROBE = ROOT / "scripts/probes/p2_written_floors/emit_window.py"


class EmitWindowIntSpelling(unittest.TestCase):
    def run_probe(self, *args):
        return subprocess.run(
            [sys.executable, str(PROBE), *args],
            capture_output=True, text=True, timeout=60, cwd=PROBE.parent,
        )

    def test_non_plain_spellings_are_refused(self):
        for spelling in ("+1", "1_0", " 1", "١"):
            with self.subTest(spelling=spelling):
                result = self.run_probe(spelling, "0", "1", "Prefix")
                self.assertEqual(result.returncode, 2, result.stderr)
                self.assertIn("invalid plain integer", result.stderr)

    def test_plain_spelling_still_parses(self):
        result = self.run_probe("0", "0", "1", "Prefix")
        self.assertEqual(result.returncode, 2, result.stderr)
        self.assertIn("RATE must be positive", result.stderr)


if __name__ == "__main__":
    unittest.main()
