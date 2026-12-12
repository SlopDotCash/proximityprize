"""Argument validation for the R387 full-line MILP probe.

Duplicate --pivot branches repeated the same MILP solve, --pivot
combined with --monomial was silently ignored (the fixed direction
replaces the pivot), a non-positive/NaN --time-limit was ignored or
passed to the solver, and a monomial whose normalized direction is
zero (exponent 0..3 mod 16) searched a degenerate zero direction.
"""

import subprocess
import sys
import unittest
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
PROBE = ROOT / "scripts/probes/probe_r387_n16k4_full_line_milp.py"


class R387MilpArguments(unittest.TestCase):
    def assert_refused(self, *args):
        result = subprocess.run([sys.executable, "-S", str(PROBE), *args],
                                capture_output=True, text=True, timeout=120)
        self.assertEqual(result.returncode, 2, f"args={args}")
        self.assertEqual(result.stdout, "", f"args={args}")
        self.assertNotIn("Traceback", result.stderr, f"args={args}")

    def test_bad_arguments_refused_before_solving(self):
        for args in [("--pivot", "4", "--pivot", "4"),
                     ("--pivot", "4", "--monomial", "5"),
                     ("--time-limit", "0"),
                     ("--time-limit", "-1"),
                     ("--time-limit", "nan"),
                     ("--time-limit", "inf"),
                     ("--monomial", "-1"),
                     ("--monomial", "0"),
                     ("--monomial", "3"),
                     ("--monomial", "16"),
                     ("--monomial", "19")]:
            with self.subTest(args=args):
                self.assert_refused(*args)


if __name__ == "__main__":
    unittest.main()
