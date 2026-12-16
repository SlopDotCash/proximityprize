"""Regression tests: integer options read plain decimal digits only."""

import subprocess
import sys
import unittest
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
PROBE = ROOT / "scripts/probes/hdinf_cap_search.py"


class HdinfCapSearchIntSpelling(unittest.TestCase):
    def run_probe(self, *args):
        return subprocess.run(
            [sys.executable, str(PROBE), *args],
            capture_output=True, text=True, timeout=60, cwd=PROBE.parent,
        )

    def test_non_plain_spellings_are_refused(self):
        for spelling in ("+2", "1_0", " 2", "٢"):
            with self.subTest(spelling=spelling):
                result = self.run_probe("scan", "--rate", spelling)
                self.assertEqual(result.returncode, 2, result.stderr)
                self.assertIn("invalid plain integer", result.stderr)

    def test_plain_spelling_still_parses(self):
        result = self.run_probe("scan", "--rate", "3")
        self.assertEqual(result.returncode, 2, result.stderr)
        self.assertIn("--rate must be a power of two", result.stderr)


if __name__ == "__main__":
    unittest.main()
