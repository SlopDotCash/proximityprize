"""Argument validation for the no-eight source7 MILP probe.

--signatures 0 indexed an empty signature list, a negative
--max-balanced-witnesses made the model trivially infeasible, and
a non-positive/NaN --timeout was passed to the solver. The z3
sibling import at module top also blocked argument handling.
"""

import subprocess
import sys
import unittest
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
PROBE = ROOT / "scripts/probes/probe_rate_quarter_noeight_source7_signatures_milp.py"


class NoeightMilpArguments(unittest.TestCase):
    def assert_refused(self, *args):
        result = subprocess.run([sys.executable, "-S", str(PROBE), *args],
                                capture_output=True, text=True, timeout=120)
        self.assertNotEqual(result.returncode, 0, f"args={args}")
        self.assertEqual(result.stdout, "", f"args={args}")
        self.assertNotIn("Traceback", result.stderr, f"args={args}")

    def test_bad_arguments_refused_before_solving(self):
        for args in [("--signatures", "0"), ("--signatures", "-1"),
                     ("--max-balanced-witnesses", "-1"),
                     ("--timeout", "0"), ("--timeout", "-1"),
                     ("--timeout", "nan"), ("--timeout", "inf")]:
            with self.subTest(args=args):
                self.assert_refused(*args)


if __name__ == "__main__":
    unittest.main()
