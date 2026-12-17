"""Argument-count validation for the order-2 search probe.

RATE, BUDGET, MODE and the M list are required and WFRAC_LO /
WFRAC_HI are optional, but a missing argument died with an
IndexError traceback (after importing fo4core, which itself fails
outside the probe directory) and extra arguments were silently
ignored.  The valid run is a long search, so only the refusals
are exercised here.
"""
import subprocess
import sys
import unittest
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
PROBE = ROOT / "scripts/probes/fourth_order_lists/order2_search.py"


class Order2SearchArguments(unittest.TestCase):
    def assert_refused(self, *args):
        result = subprocess.run(
            [sys.executable, str(PROBE), *args],
            capture_output=True, text=True, timeout=60, cwd=ROOT,
        )
        self.assertNotEqual(result.returncode, 0, result.stdout)
        self.assertIn("usage: order2_search.py", result.stderr)
        self.assertNotIn("Traceback", result.stderr)

    def test_missing_arguments_refused(self):
        for args in [(), ("2",), ("2", "bls", "common")]:
            with self.subTest(args=args):
                self.assert_refused(*args)

    def test_extra_arguments_refused(self):
        self.assert_refused("2", "bls", "common", "10", "0.30", "0.60", "EXTRA")


if __name__ == "__main__":
    unittest.main()
