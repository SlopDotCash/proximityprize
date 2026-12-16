"""Regression tests: integer options read plain decimal digits only."""

import subprocess
import sys
import unittest
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
PROBE = ROOT / "scripts/probes/probe_r386_unique_root_strata.py"


class R386IntSpelling(unittest.TestCase):
    def run_probe(self, *args):
        return subprocess.run(
            [sys.executable, str(PROBE), *args],
            capture_output=True, text=True, timeout=60, cwd=PROBE.parent,
        )

    def test_non_plain_spellings_are_refused(self):
        for spelling in ("+2", "1_0", " 2", "٢"):
            with self.subTest(spelling=spelling):
                result = self.run_probe("--n", spelling, "--p", "3")
                self.assertEqual(result.returncode, 2, result.stderr)
                self.assertIn("invalid plain integer", result.stderr)

    def test_plain_spelling_still_parses(self):
        result = self.run_probe("--n", "2", "--p", "3", "--top", "0")
        self.assertEqual(result.returncode, 2, result.stderr)
        self.assertIn("--top must be positive", result.stderr)


if __name__ == "__main__":
    unittest.main()
