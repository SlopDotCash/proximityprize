"""Refuse unknown arguments to the audits arith_lo probe."""

import subprocess
import sys
import unittest
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
PROBE = ROOT / "scripts/probes/audits_2026_11_28/tools/arith_lo.py"


class ArithLoArguments(unittest.TestCase):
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

    def test_no_arguments_still_runs(self):
        result = subprocess.run(
            [sys.executable, str(PROBE)],
            capture_output=True, text=True, timeout=60, cwd=PROBE.parent,
        )
        self.assertEqual(result.returncode, 0, result.stderr)
        self.assertIn("t 626349397 True", result.stdout)
        self.assertIn("Delta 2", result.stdout)
        self.assertIn("Q1 surplus 2 formula hD-(n-2d)= 2", result.stdout)
        self.assertIn("480946859/1073741824 480946859/1073741824 True",
                      result.stdout)


if __name__ == "__main__":
    unittest.main()
