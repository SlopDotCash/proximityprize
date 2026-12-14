"""Refuse unknown arguments to the branch entropy probe."""

import subprocess
import sys
import unittest
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
PROBE = ROOT / "docs/kb/mixed-tower-probes/branch_entropy_probe.py"


class TestBranchEntropyProbeArguments(unittest.TestCase):
    def assert_refused(self, *args):
        result = subprocess.run(
            [sys.executable, str(PROBE), *args],
            capture_output=True, text=True, timeout=60, cwd=PROBE.parent,
        )
        self.assertEqual(result.returncode, 2, f"args={args}")
        self.assertEqual(result.stdout, "", f"args={args}")
        self.assertIn("usage:", result.stderr, f"args={args}")

    def test_unknown_arguments_refused(self):
        for args in [("--bogus",), ("extra",), ("--bogus", "extra"),
                     ("--h",), ("--he",), ("--hel",)]:
            with self.subTest(args=args):
                self.assert_refused(*args)

    def test_help(self):
        for args in [("--help",), ("-h",)]:
            with self.subTest(args=args):
                result = subprocess.run(
                    [sys.executable, str(PROBE), *args],
                    capture_output=True, text=True, timeout=60, cwd=PROBE.parent,
                )
                self.assertEqual(result.returncode, 0, f"args={args}")
                self.assertIn("usage:", result.stdout, f"args={args}")


if __name__ == "__main__":
    unittest.main()
