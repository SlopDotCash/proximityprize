"""Argument validation for the odd-product sixteenth probe.

The parser accepted unambiguous abbreviations (``--work 3`` for the
documented ``--workers 3``, ``--controls`` for ``--controls-only``),
so an abbreviated spelling could start the census, or silently skip
the production census, under a spelling no document uses.
"""

import subprocess
import sys
import unittest
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
PROBE = ROOT / "scripts/probes/probe_odd_product_sixteenth.py"


class OddProductSixteenthArguments(unittest.TestCase):
    def test_abbreviated_arguments_refused(self):
        for args in [("--w", "3"), ("--work", "3"), ("--worker", "3"),
                     ("--c",), ("--controls",), ("--controls-onl",),
                     ("--h",), ("--he",), ("--hel",),
                     ("--workers", "9")]:
            with self.subTest(args=args):
                result = subprocess.run(
                    [sys.executable, "-S", str(PROBE), *args],
                    capture_output=True, text=True, timeout=30)
                self.assertEqual(result.returncode, 2, result.stdout)
                self.assertEqual(result.stdout, "")
                self.assertIn("usage:", result.stderr)
                self.assertNotIn("Traceback", result.stderr)

    def test_help_still_works(self):
        for args in [("--help",), ("-h",)]:
            with self.subTest(args=args):
                result = subprocess.run(
                    [sys.executable, "-S", str(PROBE), *args],
                    capture_output=True, text=True, timeout=30)
                self.assertEqual(result.returncode, 0, result.stderr)
                for option in ("--workers", "--controls-only"):
                    self.assertIn(option, result.stdout)


if __name__ == "__main__":
    unittest.main()
