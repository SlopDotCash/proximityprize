"""Arity validation for the five-coset moments probe.

The probe takes either no arguments (the two prize-scale endpoints) or
exactly ``n p``.  Any other arity fell through to the default endpoints,
silently discarding the caller's arguments and verifying a different
cell than the one requested, with exit 0.
"""

import subprocess
import sys
import unittest
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
PROBE = ROOT / "scripts/probes/probe_five_coset_moments.py"


class FiveCosetMomentsArguments(unittest.TestCase):
    def assert_refused(self, *args):
        result = subprocess.run(
            [sys.executable, str(PROBE), *args],
            capture_output=True, text=True, timeout=60,
        )
        self.assertNotEqual(result.returncode, 0, f"args={args}")
        self.assertNotIn("entries=", result.stdout, f"args={args}")

    def test_wrong_arity_refused_instead_of_default_run(self):
        for args in [("1073741824",), ("1", "2", "3")]:
            with self.subTest(args=args):
                self.assert_refused(*args)


if __name__ == "__main__":
    unittest.main()
