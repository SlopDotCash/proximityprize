"""Argument validation for the (2,2)-curve line stress test.

samples=0 (or negative) reported "violated: 0" over an empty sample
and exited 0; bogus N/p tracebacked and extra arguments were
ignored.
"""

import subprocess
import sys
import unittest
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
PROBE = ROOT / "scripts/probes/transfer_point_counting/tpc_line_test.py"


class TpcLineTestArguments(unittest.TestCase):
    def assert_refused(self, *args):
        result = subprocess.run([sys.executable, "-S", str(PROBE), *args],
                                capture_output=True, text=True, timeout=30)
        self.assertNotEqual(result.returncode, 0, f"args={args}")
        self.assertEqual(result.stdout, "", f"args={args}")
        self.assertNotIn("Traceback", result.stderr, f"args={args}")

    def test_bad_arguments_refused_before_sampling(self):
        for args in [("16", "49", "2", "1"), ("12", "97", "2", "1"),
                     ("16", "97", "0", "1"), ("16", "97", "-5", "1"),
                     ("x", "97", "10", "1"), ("16", "96", "10", "1"),
                     ("15", "97", "10", "1"), ("16", "97", "10"),
                     ("16", "97", "10", "1", "extra")]:
            with self.subTest(args=args):
                self.assert_refused(*args)


if __name__ == "__main__":
    unittest.main()
