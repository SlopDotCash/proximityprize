"""Argument validation for the half-radius Grassmann probe.

Accepted forms: no arguments (default search), --packing-extension, or
--witness-trade.  An unknown argument (e.g. the typo --witness-trad) was
silently ignored and the long default search ran instead, so the caller
got a different census than the one requested with no indication.
"""

import subprocess
import sys
import unittest
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
PROBE = ROOT / "scripts/probes/probe_half_radius_grassmann.py"


class HalfRadiusGrassmannArguments(unittest.TestCase):
    def test_unknown_or_multiple_modes_refused(self):
        for args in [("--witness-trad",), ("--bogus",),
                     ("--packing-extension", "--witness-trade")]:
            with self.subTest(args=args):
                result = subprocess.run(
                    [sys.executable, str(PROBE), *args],
                    capture_output=True, text=True, timeout=30,
                )
                self.assertEqual(result.returncode, 2, f"args={args}")
                self.assertIn("usage:", result.stderr)
                self.assertNotIn("trial", result.stdout)


if __name__ == "__main__":
    unittest.main()
