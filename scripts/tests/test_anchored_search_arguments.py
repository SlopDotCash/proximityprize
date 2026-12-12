"""Argument validation for the anchored residual shape search.

A negative PMAX searched no levels yet printed ``overall 0`` with the
full budget as slack and exited 0; a typo such as ``noanchr`` was
ignored and the anchored search ran instead.
"""

import subprocess
import sys
import unittest
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
PROBE = ROOT / "scripts/probes/p2_written_floors/anchored_search.py"


class AnchoredSearchArguments(unittest.TestCase):
    def test_invalid_arguments_refused(self):
        for args in [("2", "310000000", "-1"),
                     ("2", "310000000", "6", "noanchr"),
                     ("2", "310000000", "6", "noanchor", "extra")]:
            with self.subTest(args=args):
                result = subprocess.run(
                    [sys.executable, str(PROBE), *args],
                    capture_output=True, text=True, timeout=60,
                )
                self.assertEqual(result.returncode, 1, result.stdout)
                self.assertNotIn("overall", result.stdout)


if __name__ == "__main__":
    unittest.main()
