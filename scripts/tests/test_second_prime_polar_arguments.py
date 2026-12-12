"""Argument validation for the second-prime polar-safety probe.

The only accepted argument is --edge.  A typo such as --edg was
ignored: the probe ran the non-edge windows, printed ALL WINDOWS OK
and exited 0, so the caller believed the edge cases had been checked.
"""

import subprocess
import sys
import unittest
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
PROBE = ROOT / "scripts/probes/probe_second_prime_polar_safety.py"


class SecondPrimePolarArguments(unittest.TestCase):
    def test_unknown_argument_refused(self):
        for args in [("--edg",), ("--edge", "extra")]:
            with self.subTest(args=args):
                result = subprocess.run(
                    [sys.executable, str(PROBE), *args],
                    capture_output=True, text=True, timeout=60,
                )
                self.assertNotEqual(result.returncode, 0, f"args={args}")
                self.assertNotIn("ALL WINDOWS OK", result.stdout)


if __name__ == "__main__":
    unittest.main()
