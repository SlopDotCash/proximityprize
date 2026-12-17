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

    def test_abbreviated_arguments_refused(self):
        # --max/--max-e must not be silently accepted as --max-exponent,
        # and --h/--he/--hel must not be accepted as --help.
        for args in [("--max", "2"), ("--max-e", "2"), ("--h",), ("--he",), ("--hel",)]:
            with self.subTest(args=args):
                result = subprocess.run([sys.executable, str(PROBE), *args],
                                        capture_output=True, text=True, timeout=120)
                self.assertEqual(result.returncode, 2, f"args={args}")
                self.assertEqual(result.stdout, "", f"args={args}")
                self.assertIn("usage:", result.stderr, f"args={args}")

    def test_help_still_works(self):
        for args in [("--help",), ("-h",)]:
            with self.subTest(args=args):
                result = subprocess.run([sys.executable, str(PROBE), *args],
                                        capture_output=True, text=True, timeout=120)
                self.assertEqual(result.returncode, 0, result.stderr)
                self.assertIn("usage:", result.stdout)

if __name__ == "__main__":
    unittest.main()
