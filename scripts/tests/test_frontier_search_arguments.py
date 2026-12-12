"""Argument validation for the p2 written-floors frontier search.

Rate 0 divided by zero, duplicate error counts/levels repeated the
search (four identical NONE lines for e=100,100 p=0,0), a negative
value-degree drop silently searched nothing, and bogus or duplicate
range entries tracebacked or repeated work.
"""

import subprocess
import sys
import unittest
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
PROBE = ROOT / "scripts/probes/p2_written_floors/frontier_search.py"


class FrontierSearchArguments(unittest.TestCase):
    def assert_refused(self, *args):
        result = subprocess.run([sys.executable, "-S", str(PROBE), *args],
                                capture_output=True, text=True, timeout=60)
        self.assertNotEqual(result.returncode, 0, f"args={args}")
        self.assertEqual(result.stdout, "", f"args={args}")
        self.assertNotIn("Traceback", result.stderr, f"args={args}")

    def test_invalid_window_and_level_inputs(self):
        for args in [("2", "310000000", "all", "--pmax", "-1"),
                     ("2", "310000000", "0", "--r1", "20:19"),
                     ("2", "310000000", "-1"), ("2", "310000000", "7"),
                     ("2", "100", "0", "--r1", ""),
                     ("2", "100", "0", "--r1", "0:5"),
                     ("2", "100,500000000", "0"),
                     ("2", "1073741824", "0"), ("1073741824", "100", "0")]:
            with self.subTest(args=args):
                self.assert_refused(*args)

    def test_small_window_includes_a_single_level_ladder(self):
        # A companion of degree two has no eligible ladder top above 1.
        for flags in ([], ["-O"]):
            result = subprocess.run(
                [sys.executable, "-S", *flags, str(PROBE),
                 "2", "100", "0", "--r1", "2:5", "--r2", "3:8"],
                capture_output=True, text=True, timeout=60)
            self.assertEqual(result.returncode, 0, result.stderr)
            self.assertIn("max 102 ", result.stdout)
            self.assertIn("ladder dense1 [(1, 1)]", result.stdout)

    def test_bad_arguments_refused_before_searching(self):
        for args in [("0", "100", "0"), ("-2", "100", "0"),
                     ("2", "-1", "0"), ("2", "100,100", "0"),
                     ("2", "100", "0,0"), ("2", "x", "0"),
                     ("2", "100", "x"), ("2", "100", "0", "--dv1", "-1"),
                     ("2", "100", "0", "--dv2", "-1"),
                     ("2", "100", "0", "--hdiv", "0"),
                     ("2", "100", "0", "--r1", "19,19"),
                     ("2", "100", "0", "--r1", "bogus"),
                     ("2", "100", "0", "--r2", "24:20"),
                     ("2", "100", "0", "--u2", "0,-1"),
                     ("2", "100", "0", "--r1", "1:2:3")]:
            with self.subTest(args=args):
                self.assert_refused(*args)


if __name__ == "__main__":
    unittest.main()
