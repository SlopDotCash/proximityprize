"""Argument validation for residual_census.py.

argparse accepts any unambiguous long-option prefix by default, so a
truncated --ou was silently taken as --out and the census was written
to a path named by an option the caller did not spell out.
"""

import subprocess
import sys
import unittest
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
SCRIPT = ROOT / "scripts/residual_census.py"


class ResidualCensusArguments(unittest.TestCase):
    def test_abbreviated_long_options_refused(self):
        for args in [("--ou", "census.json"), ("--ro", "."),
                     ("--wi", "census.md")]:
            with self.subTest(args=args):
                result = subprocess.run(
                    [sys.executable, "-S", str(SCRIPT), *args],
                    capture_output=True, text=True, timeout=30)
                self.assertNotEqual(result.returncode, 0, result.stderr)
                self.assertIn("unrecognized arguments", result.stderr)
                self.assertEqual(result.stdout, "")
                self.assertNotIn("Traceback", result.stderr)


if __name__ == "__main__":
    unittest.main()
