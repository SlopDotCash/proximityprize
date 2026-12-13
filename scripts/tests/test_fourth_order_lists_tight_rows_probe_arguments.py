"""Argument validation for the fourth order lists tight rows probe.

The probe takes no arguments but only echoed them in its command
line, so a typo'd flag ran the full check and printed its verdict
as if the requested run had happened."""

import subprocess
import sys
import unittest
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
PROBE = ROOT / "scripts/probes/fourth_order_lists/tight_rows_probe.py"


class TightRowsProbeArguments(unittest.TestCase):
    def assert_refused(self, *args):
        result = subprocess.run(
            [sys.executable, str(PROBE), *args],
            capture_output=True, text=True, timeout=60, cwd=PROBE.parent,
        )
        self.assertNotEqual(result.returncode, 0, f"args={args}")
        self.assertEqual(result.stdout, "", f"args={args}")
        self.assertNotIn("Traceback", result.stderr, f"args={args}")

    def test_invalid_arguments_refused(self):
        for args in [('--bogus',), ('extra',)]:
            with self.subTest(args=args):
                self.assert_refused(*args)

    def test_valid_run_still_works(self):
        result = subprocess.run(
            [sys.executable, str(PROBE), *()],
            capture_output=True, text=True, timeout=300, cwd=PROBE.parent,
        )
        self.assertEqual(result.returncode, 0, result.stderr)
        self.assertIn('tight row count', result.stdout)


if __name__ == "__main__":
    unittest.main()
