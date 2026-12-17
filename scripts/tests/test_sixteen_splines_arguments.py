"""Prime validation for the sixteen-splines census.

Only the four fields in EXPECTED can ever pass, because the census
result is asserted against ``EXPECTED[p]``.  A valid prime outside
the table (193) ran the full census and then died with
``KeyError: 193``; a repeated prime ran its census twice.
"""

import subprocess
import sys
import unittest
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
PROBE = ROOT / "scripts/probes/probe_quarter_sixteen_splines.py"


class SixteenSplinesArguments(unittest.TestCase):
    def assert_refused(self, *args):
        result = subprocess.run(
            [sys.executable, str(PROBE), *args],
            capture_output=True, text=True, timeout=120,
        )
        self.assertNotEqual(result.returncode, 0, f"args={args}")
        self.assertNotIn("weighted assignments", result.stdout,
                         f"args={args}")
        self.assertNotIn("Traceback", result.stderr, f"args={args}")

    def test_untested_or_repeated_prime_refused(self):
        for args in [("193",), ("65",), ("97", "97"), ("97", "193")]:
            with self.subTest(args=args):
                self.assert_refused(*args)


if __name__ == "__main__":
    unittest.main()
