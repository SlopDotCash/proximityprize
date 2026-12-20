"""Argument validation for the Paley principal signs probe.

The probe takes no arguments but accepted abbreviated help flags: a truncated
``--hel`` printed help and exited 0 instead of being refused, so the probe's
checks silently never ran.
"""
import subprocess
import sys
import unittest
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
PROBE = ROOT / "scripts/probes/probe_paley_principal_signs.py"


class PaleyPrincipalSignsArguments(unittest.TestCase):
    def run_probe(self, *args):
        return subprocess.run([sys.executable, str(PROBE), *args],
                              capture_output=True, text=True, timeout=120,
                              cwd=PROBE.parent)

    def assert_refused(self, *args):
        result = self.run_probe(*args)
        self.assertNotEqual(result.returncode, 0, result.stdout)
        self.assertNotIn("Traceback", result.stderr)
        self.assertIn("usage:", result.stderr)
        return result

    def test_unknown_arguments_refused(self):
        for args in [("--bogus",), ("extra",)]:
            with self.subTest(args=args):
                result = self.assert_refused(*args)
                self.assertEqual(result.stdout, '')

    def test_abbreviated_help_arguments_refused(self):
        for args in [("--h",), ("--he",), ("--hel",)]:
            with self.subTest(args=args):
                result = self.run_probe(*args)
                self.assertNotEqual(result.returncode, 0, result.stdout)
                self.assertEqual(result.stdout, "", f"args={args}")
                self.assertNotIn("Traceback", result.stderr, f"args={args}")
                self.assertIn("usage:", result.stderr, f"args={args}")

    def test_help_still_works(self):
        result = self.run_probe("--help")
        self.assertEqual(result.returncode, 0, result.stderr)
        self.assertIn("usage:", result.stdout)
        self.assertIn("Exact group-ring tests for principal", result.stdout)

    def test_valid_run_still_works(self):
        result = self.run_probe()
        self.assertEqual(result.returncode, 0, result.stderr)
        self.assertIn('9 Jacobi identities', result.stdout)
        self.assertIn('169 discriminant histograms', result.stdout)


if __name__ == "__main__":
    unittest.main()
