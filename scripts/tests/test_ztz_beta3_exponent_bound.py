"""Exponent bound for the ZTZ beta-3 ladder probe.

At k >= 26 the window [n^3, 2 n^3] leaves the range where the
twelve-base Miller-Rabin is proven exact, so the probe
tracebacked with that ValueError from is_prime instead of
refusing the exponent up front."""

import subprocess
import sys
import unittest
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
PROBE = ROOT / "scripts/probes/probe_ztz_beta3_ladder.py"


class ZtzBeta3ExponentBound(unittest.TestCase):
    def assert_refused(self, *args):
        result = subprocess.run(
            [sys.executable, str(PROBE), *args],
            capture_output=True, text=True, timeout=60, cwd=PROBE.parent,
        )
        self.assertNotEqual(result.returncode, 0, f"args={args}")
        self.assertEqual(result.stdout, "", f"args={args}")
        self.assertNotIn("Traceback", result.stderr, f"args={args}")

    def test_invalid_arguments_refused(self):
        for args in [('26',), ('100',), ('9', '26')]:
            with self.subTest(args=args):
                self.assert_refused(*args)


if __name__ == "__main__":
    unittest.main()
