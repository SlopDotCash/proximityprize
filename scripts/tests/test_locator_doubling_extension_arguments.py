"""Argument validation for the locator doubling extension probe.

Extra arguments were ignored and the search ran exiting 0; a
non-numeric P tracebacks at the module-level int() parse; a
composite P such as 65 (which passes the (P - 1) % 32 assert) also
ran to completion exiting 0, printing an extensions report computed
over a ring that is not a field instead of being refused up front.
"""

import subprocess
import sys
import unittest
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
PROBE = ROOT / "scripts/probes/probe_rate_quarter_locator_doubling_extension.py"


class LocatorDoublingExtensionArguments(unittest.TestCase):
    def run_probe(self, *args):
        return subprocess.run(
            [sys.executable, str(PROBE), *args],
            capture_output=True, text=True, timeout=60,
        )

    def test_invalid_arguments_refused(self):
        for args in [("193", "EXTRA"), ("65",), ("98",), ("abc",)]:
            with self.subTest(args=args):
                result = self.run_probe(*args)
                self.assertEqual(result.returncode, 1, result.stdout)
                self.assertNotIn("extensions", result.stdout)
                self.assertNotIn("Traceback", result.stderr)

    def test_valid_prime_still_runs(self):
        result = self.run_probe("193")
        self.assertEqual(result.returncode, 0, result.stderr)
        self.assertIn("'extensions': 0", result.stdout)


if __name__ == "__main__":
    unittest.main()
