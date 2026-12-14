"""Refuse abbreviated and unknown arguments to the late_eleven probe.

The probe's options are --full (recompute geometric certificate arithmetic) and --part. Abbreviations
such as --fu and --pa must not be silently accepted as --full and --part; only the exact
--full, --part and -h/--help spellings work."""

import subprocess
import sys
import unittest
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
PROBE = ROOT / "scripts/probes/fourth_order_lists/late_eleven.py"


class TestLateElevenArguments(unittest.TestCase):
    def run_probe(self, *args):
        return subprocess.run(
            [sys.executable, str(PROBE), *args],
            capture_output=True, text=True, timeout=60, cwd=PROBE.parent,
        )

    def assert_refused(self, *args):
        result = self.run_probe(*args)
        self.assertEqual(result.returncode, 2, f"args={args}")
        self.assertEqual(result.stdout, "", f"args={args}")
        self.assertNotIn("Traceback", result.stderr, f"args={args}")
        self.assertIn("usage:", result.stderr, f"args={args}")

    def test_unknown_arguments_refused(self):
        for args in [("--bogus",), ("extra",), ("--bogus", "extra")]:
            with self.subTest(args=args):
                self.assert_refused(*args)

    def test_abbreviated_full_arguments_refused(self):
        for args in [("--f",), ("--fu",), ("--ful",)]:
            with self.subTest(args=args):
                self.assert_refused(*args)

    def test_abbreviated_part_arguments_refused(self):
        for args in [("--p", "primary"), ("--pa", "primary"), ("--par", "primary")]:
            with self.subTest(args=args):
                self.assert_refused(*args)

    def test_abbreviated_help_arguments_refused(self):
        for args in [("--h",), ("--he",), ("--hel",)]:
            with self.subTest(args=args):
                self.assert_refused(*args)

    def test_help_still_works(self):
        for args in [("--help",), ("-h",)]:
            with self.subTest(args=args):
                result = self.run_probe(*args)
                self.assertEqual(result.returncode, 0, result.stderr)
                self.assertIn("usage:", result.stdout)


if __name__ == "__main__":
    unittest.main()
