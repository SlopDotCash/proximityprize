"""Argument validation for the mu32 radius-ten four-list probe.

Extra arguments were ignored and the search ran exiting 0; a missing
argument died with an IndexError traceback, and a composite P such as
65 hung in the search for a quadratic non-residue instead of being
refused up front.
"""

import subprocess
import sys
import unittest
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
PROBE = ROOT / "scripts/probes/probe_mu32_radius_ten_four_list.py"


class Mu32RadiusTenFourListArguments(unittest.TestCase):
    def run_probe(self, *args):
        return subprocess.run(
            [sys.executable, str(PROBE), *args],
            capture_output=True, text=True, timeout=60,
        )

    def test_invalid_arguments_refused(self):
        for args in [("97", "EXTRA"), (), ("65",), ("98",), ("abc",)]:
            with self.subTest(args=args):
                result = self.run_probe(*args)
                self.assertEqual(result.returncode, 1, result.stdout)
                self.assertNotIn("error counts", result.stdout)
                self.assertNotIn("Traceback", result.stderr)

    def test_valid_prime_still_runs(self):
        result = self.run_probe("97")
        self.assertEqual(result.returncode, 0, result.stderr)
        self.assertIn("error counts [8, 10, 10, 10]", result.stdout)


if __name__ == "__main__":
    unittest.main()
