"""Argument validation for the common-factor trade probe.

The probe takes one optional integer ``d``.  A second argument was
silently ignored (``1 --bogus`` ran the full certificate and exited
0), and a non-numeric or out-of-range ``d`` died with a traceback
from ``int()`` or a bare assert.
"""

import subprocess
import sys
import unittest
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
PROBE = ROOT / "scripts/probes/probe_rate_quarter_common_factor_trade.py"


class CommonFactorTradeArguments(unittest.TestCase):
    def assert_refused(self, *args):
        result = subprocess.run(
            [sys.executable, str(PROBE), *args],
            capture_output=True, text=True, timeout=120,
            cwd=PROBE.parent,
        )
        self.assertNotEqual(result.returncode, 0, f"args={args}")
        self.assertNotIn("common_factor_degree", result.stdout,
                         f"args={args}")
        self.assertNotIn("Traceback", result.stderr, f"args={args}")

    def test_invalid_arguments_refused(self):
        for args in [("1", "--bogus"), ("0",), ("-1",),
                     ("999999999",), ("x",)]:
            with self.subTest(args=args):
                self.assert_refused(*args)


if __name__ == "__main__":
    unittest.main()
