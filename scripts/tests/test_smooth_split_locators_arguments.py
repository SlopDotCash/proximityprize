"""Argument validation for the smooth split locators probe.

Extra positional arguments were ignored and the default-field search
ran to completion exiting 0; a composite P such as 65 never returned
from the primitive-root search instead of being refused up front.
"""

import subprocess
import sys
import unittest
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
PROBE = ROOT / "scripts/probes/probe_rate_quarter_smooth_split_locators.py"


class SmoothSplitLocatorsArguments(unittest.TestCase):
    def test_invalid_arguments_refused(self):
        for args in [("97", "999"), ("65",), ("98",)]:
            with self.subTest(args=args):
                result = subprocess.run(
                    [sys.executable, str(PROBE), *args],
                    capture_output=True, text=True, timeout=60,
                )
                self.assertEqual(result.returncode, 1, result.stdout)
                self.assertNotIn("disjoint_collinear_triples", result.stdout)


if __name__ == "__main__":
    unittest.main()
