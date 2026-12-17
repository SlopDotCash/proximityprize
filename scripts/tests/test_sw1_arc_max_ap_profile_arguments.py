"""Argument validation for the SW1 arc/AP occupancy profile probe.

Accepted forms: no arguments (full plan) or --fast (reduced plan).
An unknown argument such as the typo --fas was silently ignored and
the full plan ran instead, so the caller who asked for the fast
profile got the long run with no indication.  Validation runs before
the probe's numpy/sympy imports (sympy is absent from the validation
environment, so validating only in main() exited 1 on the import
instead of 2 on the usage error), guarded so importing the module
(as other tests do) stays unaffected.
"""

import subprocess
import sys
import unittest
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
PROBE = ROOT / "scripts/probes/sw1_arc_max_ap_profile.py"


class Sw1ArcMaxApProfileArguments(unittest.TestCase):
    def test_unknown_arguments_refused(self):
        for args in [("--fas",), ("--bogus",), ("--fast", "--bogus")]:
            with self.subTest(args=args):
                result = subprocess.run(
                    [sys.executable, str(PROBE), *args],
                    capture_output=True, text=True, timeout=30,
                )
                self.assertEqual(result.returncode, 2, f"args={args}")
                self.assertIn("usage:", result.stderr)
                self.assertNotIn("=== n=", result.stdout)


if __name__ == "__main__":
    unittest.main()
