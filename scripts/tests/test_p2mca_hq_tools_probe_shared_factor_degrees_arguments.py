"""Refuse unknown arguments to the p2mca hq tools shared factor degrees probe."""

import subprocess
import sys
import unittest
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
PROBE = ROOT / "scripts/probes/audits_2026_11_28/p2mca_hq_tools/probe_shared_factor_degrees.py"


class TestP2mcaHqToolsSharedFactorDegreesArguments(unittest.TestCase):
    def assert_refused(self, *args):
        result = subprocess.run(
            [sys.executable, str(PROBE), *args],
            capture_output=True, text=True, timeout=60, cwd=PROBE.parent,
        )
        self.assertNotEqual(result.returncode, 0, f"args={args}")
        self.assertEqual(result.stdout, "", f"args={args}")
        self.assertNotIn("Traceback", result.stderr, f"args={args}")
        self.assertIn("usage:", result.stderr, f"args={args}")

    def test_unknown_arguments_refused(self):
        for args in [("--bogus",), ("extra",), ("--bogus", "extra")]:
            with self.subTest(args=args):
                self.assert_refused(*args)

    def test_abbreviated_flags_refused(self):
        for args in [("--h",), ("--he",), ("--hel",)]:
            with self.subTest(args=args):
                self.assert_refused(*args)

    def test_help(self):
        result = subprocess.run(
            [sys.executable, str(PROBE), "--help"],
            capture_output=True, text=True, timeout=60, cwd=PROBE.parent,
        )
        self.assertEqual(result.returncode, 0)
        self.assertIn("usage:", result.stdout)
        self.assertIn("shared residual degrees", result.stdout)


if __name__ == "__main__":
    unittest.main()
