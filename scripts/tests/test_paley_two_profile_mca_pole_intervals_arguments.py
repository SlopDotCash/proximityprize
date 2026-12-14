"""Argument validation for the paley two-profile and MCA pole intervals probes.

Both parsers accepted unambiguous abbreviations of ``--help``
(``--h``, ``--he``, ``--hel``), so an abbreviated spelling no
document uses exited 0 as if help had been requested exactly.
"""

import subprocess
import sys
import unittest
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
PROBES = (
    ROOT / "scripts/probes/probe_paley_two_profile.py",
    ROOT / "scripts/probes/probe_mca_pole_intervals.py",
)


class AbbreviatedArguments(unittest.TestCase):
    def test_abbreviated_arguments_refused(self):
        for probe in PROBES:
            for args in [("--h",), ("--he",), ("--hel",)]:
                with self.subTest(probe=probe.name, args=args):
                    result = subprocess.run(
                        [sys.executable, "-S", str(probe), *args],
                        capture_output=True, text=True, timeout=30)
                    self.assertEqual(result.returncode, 2, result.stdout)
                    self.assertEqual(result.stdout, "")
                    self.assertIn("usage:", result.stderr)
                    self.assertNotIn("Traceback", result.stderr)

    def test_help_still_works(self):
        for probe in PROBES:
            for args in [("--help",), ("-h",)]:
                with self.subTest(probe=probe.name, args=args):
                    result = subprocess.run(
                        [sys.executable, "-S", str(probe), *args],
                        capture_output=True, text=True, timeout=30)
                    self.assertEqual(result.returncode, 0, result.stderr)
                    self.assertIn("--help", result.stdout)


if __name__ == "__main__":
    unittest.main()
