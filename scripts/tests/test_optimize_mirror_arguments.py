"""Argument validation for the mirror optimize probe.

A negative PMAX with the default level list searched no levels yet
printed ``overall 0`` with the full budget as slack and exited 0; a
typo such as ``anchr`` was ignored and the unanchored search ran.
"""

import subprocess
import sys
import unittest
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
PROBE = ROOT / "scripts/probes/p2_written_floors/optimize_mirror.py"


class OptimizeMirrorArguments(unittest.TestCase):
    def test_invalid_arguments_refused(self):
        for args in [("2", "310285000", "-1"),
                     ("2", "310285000", "6", "256", "all", "anchr"),
                     ("2", "310285000", "6", "256", "7"),
                     ("2", "310285000", "6", "256", "-1")]:
            with self.subTest(args=args):
                result = subprocess.run(
                    [sys.executable, str(PROBE), *args],
                    capture_output=True, text=True, timeout=60,
                )
                self.assertEqual(result.returncode, 1, result.stdout)
                self.assertNotIn("overall", result.stdout)


if __name__ == "__main__":
    unittest.main()
