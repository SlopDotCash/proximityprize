"""Argument validation for the prime field multiplier height probe.

``--height`` was accepted under any unambiguous abbreviation
(``--hei``, ``--heigh``), so a mistyped or truncated flag silently
ran the search instead of reporting a usage error.
"""

import subprocess
import sys
import unittest
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
PROBE = ROOT / "scripts/probes/probe_prime_field_multiplier_height.py"


class PrimeFieldMultiplierHeightArguments(unittest.TestCase):
    def run_probe(self, *args):
        return subprocess.run([sys.executable, str(PROBE), *args],
                              capture_output=True, text=True, timeout=120)

    def test_abbreviated_arguments_refused(self):
        for args in [("--hei", "1"), ("--heigh", "1"), ("--h", "1")]:
            with self.subTest(args=args):
                result = self.run_probe(*args)
                self.assertEqual(result.returncode, 2, f"args={args}")
                self.assertEqual(result.stdout, "", f"args={args}")
                self.assertIn("usage:", result.stderr, f"args={args}")
                self.assertNotIn("Traceback", result.stderr, f"args={args}")

    def test_help_still_works(self):
        for args in [("--help",), ("-h",)]:
            with self.subTest(args=args):
                result = self.run_probe(*args)
                self.assertEqual(result.returncode, 0, result.stderr)
                self.assertIn("usage:", result.stdout)

    def test_valid_run_still_works(self):
        result = self.run_probe("--height", "1")
        self.assertEqual(result.returncode, 0, result.stderr)
        self.assertIn("height=1 all powers distinct", result.stdout)


if __name__ == "__main__":
    unittest.main()
