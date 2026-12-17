"""Argument validation for the written-floors optimize probe.

A negative PMAX searched no levels, printed nothing, and exited 0;
extra positional arguments were ignored.
"""

import subprocess
import sys
import unittest
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
PROBE = ROOT / "scripts/probes/p2_written_floors/optimize.py"


class OptimizeArguments(unittest.TestCase):
    def test_invalid_arguments_refused(self):
        for args in [("2", "310285000", "-1"),
                     ("2", "310285000", "6", "extra")]:
            with self.subTest(args=args):
                result = subprocess.run(
                    [sys.executable, str(PROBE), *args],
                    capture_output=True, text=True, timeout=60,
                )
                self.assertEqual(result.returncode, 1, result.stdout)
                self.assertNotIn("p=", result.stdout)


if __name__ == "__main__":
    unittest.main()
