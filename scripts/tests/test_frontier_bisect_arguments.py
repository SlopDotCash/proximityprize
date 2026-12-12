"""Argument validation for the p2 written-floors frontier bisect.

Rate 0 divided by zero inside the search, a bogus --order tracebacked,
a repeated or incomplete --order re-searched levels or bisected on a
subset of levels while claiming the full frontier, and negative
drops / a zero --hdiv were passed through.
"""

import subprocess
import sys
import unittest
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
PROBE = ROOT / "scripts/probes/p2_written_floors/frontier_bisect.py"


class FrontierBisectArguments(unittest.TestCase):
    def assert_refused(self, *args):
        result = subprocess.run([sys.executable, "-S", str(PROBE), *args],
                                capture_output=True, text=True, timeout=20)
        self.assertNotEqual(result.returncode, 0, f"args={args}")
        self.assertEqual(result.stdout, "", f"args={args}")
        self.assertNotIn("Traceback", result.stderr, f"args={args}")

    def test_invalid_bounds_and_empty_ranges(self):
        for args in [("2", "100", "50"), ("2", "50", "50"),
                     ("2", "50", "100", "--pmax", "-1"),
                     ("2", "50", "100", "--order", "7"),
                     ("2", "50", "100", "--r2", "50:24"),
                     ("2", "50", "100", "--r1", "0:2"),
                     ("2", "50", "500000000")]:
            with self.subTest(args=args):
                self.assert_refused(*args)

    def test_adjacent_endpoints_are_checked(self):
        common = ["--pmax", "0", "--order", "0", "--r1", "2", "--r2", "3"]
        self.assert_refused("2", "100", "101", *common)
        self.assert_refused("2", "310000000", "310000001", *common)

    def test_bad_arguments_refused_before_bisecting(self):
        for args in [("0", "0", "10"), ("2", "-1", "10"),
                     ("2", "0", "10", "--order", "x"),
                     ("2", "0", "10", "--order", "0,0,1,2,3,4,5"),
                     ("2", "0", "10", "--order", "0,1"),
                     ("2", "0", "10", "--order", ""),
                     ("2", "0", "10", "--dv1", "-1"),
                     ("2", "0", "10", "--dv2", "-1"),
                     ("2", "0", "10", "--hdiv", "0"),
                     ("2", "0", "10", "--r1", "19,19"),
                     ("2", "0", "10", "--u2", "0,-1")]:
            with self.subTest(args=args):
                self.assert_refused(*args)


if __name__ == "__main__":
    unittest.main()
