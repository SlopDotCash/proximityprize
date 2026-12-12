"""Argument validation for the frontier bisect probe.

With LO above HI the bisection loop never ran and the probe printed a
false ``frontier: largest feasible 100, smallest infeasible 50`` line
before its final check.
"""

import subprocess
import sys
import unittest
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
PROBE = ROOT / "scripts/probes/p2_written_floors/frontier_bisect.py"


class FrontierBisectArguments(unittest.TestCase):
    def test_invalid_arguments_refused(self):
        for args in [("2", "100", "50"),
                     ("2", "50", "50"),
                     ("2", "50", "100", "--pmax", "-1"),
                     ("2", "50", "100", "--order", "7"),
                     ("2", "50", "100", "--r2", "50:24")]:
            with self.subTest(args=args):
                result = subprocess.run(
                    [sys.executable, str(PROBE), *args],
                    capture_output=True, text=True, timeout=60,
                )
                self.assertEqual(result.returncode, 2, result.stdout)
                self.assertNotIn("frontier:", result.stdout)


if __name__ == "__main__":
    unittest.main()
