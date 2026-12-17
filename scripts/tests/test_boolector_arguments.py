"""Argument validation for the Boolector signature probe.

--signatures 0 indexed an empty signature list, a negative
--max-balanced-witnesses wrapped in the 5-bit count and silently
dropped the constraint, an out-of-range --regular-count wrapped
likewise, a non-positive --timeout was passed to Boolector, and an
unwritable or source-naming --output was found only after building
the instance. The z3 import at module top also blocked argument
handling where z3 is absent.
"""

import subprocess
import sys
import tempfile
import unittest
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
PROBE = ROOT / "scripts/probes/probe_rate_quarter_noeight_source7_signatures_boolector.py"


class BoolectorArguments(unittest.TestCase):
    def assert_refused(self, *args):
        result = subprocess.run([sys.executable, "-S", str(PROBE), *args],
                                capture_output=True, text=True, timeout=30)
        self.assertNotEqual(result.returncode, 0, f"args={args}")
        self.assertEqual(result.stdout, "", f"args={args}")
        self.assertNotIn("Traceback", result.stderr, f"args={args}")

    def test_bad_arguments_refused_before_building(self):
        with tempfile.TemporaryDirectory() as folder:
            for args in [("--signatures", "0"), ("--signatures", "-1"),
                         ("--max-balanced-witnesses", "-1"),
                         ("--regular-count", "-1"),
                         ("--regular-count", "14"),
                         ("--timeout", "0"), ("--timeout", "-1"),
                         ("--output", str(Path(folder) / "missing" / "o.smt2")),
                         ("--output", str(PROBE))]:
                with self.subTest(args=args):
                    self.assert_refused(*args)


if __name__ == "__main__":
    unittest.main()
