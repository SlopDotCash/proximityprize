"""Argument validation for the order-4 truncated-jet probe.

A rate outside the tabulated {2,4,8,16} ran the search before
KeyError-ing on the order-3 comparison, a repeated rate repeated
the run, a bogus rate tracebacked, and extra arguments were
ignored.
"""

import subprocess
import sys
import unittest
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
PROBE = ROOT / "scripts/probes/fourth_order_lists/order4_truncated.py"


class Order4TruncatedArguments(unittest.TestCase):
    def assert_refused(self, *args):
        result = subprocess.run([sys.executable, "-S", str(PROBE), *args],
                                capture_output=True, text=True, timeout=30)
        self.assertNotEqual(result.returncode, 0, f"args={args}")
        self.assertEqual(result.stdout, "", f"args={args}")
        self.assertNotIn("Traceback", result.stderr, f"args={args}")

    def test_bad_rates_refused_before_running(self):
        for args in [("3",), ("2,2",), ("x",), ("",), ("2", "extra")]:
            with self.subTest(args=args):
                self.assert_refused(*args)


if __name__ == "__main__":
    unittest.main()
