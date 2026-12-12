"""Argument validation for the frontier search probe.

``all`` with a negative --pmax searched no levels, printed nothing,
and exited 0; a reversed ``--r1 20:19`` range printed ``NONE`` and
exited 0, indistinguishable from no certificate in range.
"""

import subprocess
import sys
import unittest
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
PROBE = ROOT / "scripts/probes/p2_written_floors/frontier_search.py"


class FrontierSearchArguments(unittest.TestCase):
    def test_invalid_arguments_refused(self):
        for args in [("2", "310000000", "all", "--pmax", "-1"),
                     ("2", "310000000", "0", "--r1", "20:19"),
                     ("2", "310000000", "-1"),
                     ("2", "310000000", "7")]:
            with self.subTest(args=args):
                result = subprocess.run(
                    [sys.executable, str(PROBE), *args],
                    capture_output=True, text=True, timeout=60,
                )
                self.assertEqual(result.returncode, 2, result.stdout)
                self.assertNotIn("NONE", result.stdout)


if __name__ == "__main__":
    unittest.main()
