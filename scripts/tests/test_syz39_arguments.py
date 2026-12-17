"""Argument validation for the SYZ39 bad-prime probe.

The banner printed before the n values were parsed, a bogus value
tracebacked, and a repeated n repeated the whole analysis.
"""

import subprocess
import sys
import unittest
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
PROBE = ROOT / "scripts/probes/probe_syz39_sylvester_badprime_structure.py"


class Syz39Arguments(unittest.TestCase):
    def assert_refused(self, *args):
        result = subprocess.run([sys.executable, "-S", str(PROBE), *args],
                                capture_output=True, text=True, timeout=60)
        self.assertNotEqual(result.returncode, 0, f"args={args}")
        self.assertEqual(result.stdout, "", f"args={args}")
        self.assertNotIn("Traceback", result.stderr, f"args={args}")

    def test_empty_band_geometry_refused(self):
        # Check every order before printing, even when a valid one comes first.
        for args in [("4",), ("12",), ("13", "12")]:
            with self.subTest(args=args):
                self.assert_refused(*args)

    def test_zero_minors_do_not_hide_rank_failures(self):
        result = subprocess.run(
            [sys.executable, "-S", str(PROBE), "7"],
            capture_output=True, text=True, timeout=120)
        self.assertEqual(result.returncode, 0, result.stderr)
        self.assertIn("no nonzero sampled minor: 2", result.stdout)
        self.assertIn("rank failures without a norm filter: [29, 43", result.stdout)
        self.assertIn("configs with norm filter: 28", result.stdout)

    def test_bad_arguments_refused_before_banner(self):
        for args in [("abc",), ("13", "13"), ("0",), ("-3",)]:
            with self.subTest(args=args):
                self.assert_refused(*args)


if __name__ == "__main__":
    unittest.main()
