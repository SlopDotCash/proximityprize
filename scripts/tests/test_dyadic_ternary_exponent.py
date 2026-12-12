"""--max-exponent validation for the dyadic ternary norm probe.

``--max-exponent`` below 2 checked no orders at all yet exited 0,
and the flint import at module top made even that silent no-op
unreachable without python-flint installed.
"""

import subprocess
import sys
import unittest
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
PROBE = ROOT / "scripts/probes/probe_dyadic_ternary_norm.py"


class DyadicTernaryExponent(unittest.TestCase):
    def assert_refused(self, *args):
        result = subprocess.run([sys.executable, str(PROBE), *args],
                                capture_output=True, text=True, timeout=120)
        self.assertNotEqual(result.returncode, 0, f"args={args}")
        self.assertEqual(result.stdout, "", f"args={args}")
        self.assertNotIn("Traceback", result.stderr, f"args={args}")

    def test_max_exponent_below_two_refused(self):
        for value in ("1", "0", "-3"):
            with self.subTest(value=value):
                self.assert_refused("--max-exponent", value)


if __name__ == "__main__":
    unittest.main()
