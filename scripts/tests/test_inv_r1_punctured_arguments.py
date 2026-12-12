"""Argument validation for the punctured-domain R1 bound.

A repeated s repeated the bound computation, a non-power-of-two s
printed bounds for a domain that is not mu_s at the stated rates,
a tiny s tracebacked, and a bogus s tracebacked.
"""

import subprocess
import sys
import unittest
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
PROBE = ROOT / "scripts/probes/list_inverse_theorem/inv_r1_punctured.py"


class InvR1PuncturedArguments(unittest.TestCase):
    def assert_refused(self, *args):
        result = subprocess.run([sys.executable, "-S", str(PROBE), *args],
                                capture_output=True, text=True, timeout=20)
        self.assertNotEqual(result.returncode, 0, f"args={args}")
        self.assertEqual(result.stdout, "", f"args={args}")
        self.assertNotIn("Traceback", result.stderr, f"args={args}")

    def test_bad_s_refused_before_computing(self):
        for args in [("32", "32"), ("12",), ("4",), ("0",), ("x",)]:
            with self.subTest(args=args):
                self.assert_refused(*args)


if __name__ == "__main__":
    unittest.main()
