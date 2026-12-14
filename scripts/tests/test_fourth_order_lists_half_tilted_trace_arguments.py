"""Refuse unknown arguments to the fourth-order half tilted trace probe."""

import subprocess
import sys
import unittest
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
PROBE = ROOT / "scripts/probes/fourth_order_lists/half_tilted_trace.py"


class HalfTiltedTraceArguments(unittest.TestCase):
    def assert_refused(self, *args):
        result = subprocess.run(
            [sys.executable, str(PROBE), *args],
            capture_output=True, text=True, timeout=60, cwd=PROBE.parent,
        )
        self.assertNotEqual(result.returncode, 0, f"args={args}")
        self.assertEqual(result.stdout, "", f"args={args}")
        self.assertNotIn("Traceback", result.stderr, f"args={args}")
        self.assertEqual(result.stderr, f"usage: {PROBE.name}\n", f"args={args}")

    def test_unknown_arguments_refused(self):
        for args in [("--bogus",), ("extra",), ("--bogus", "extra"), ("--",), ("",)]:
            with self.subTest(args=args):
                self.assert_refused(*args)

    def test_import_ignores_host_arguments(self):
        result = subprocess.run(
            [sys.executable, "-B", "-c",
             f"from scripts.probes.fourth_order_lists import {PROBE.stem} as probe\n"
             "raise SystemExit(0 if callable(probe.verify) else 1)", "--host-option"],
            capture_output=True, text=True, timeout=60, cwd=ROOT,
        )
        self.assertEqual(result.returncode, 0, result.stderr)
        self.assertEqual(result.stdout, "")
        self.assertEqual(result.stderr, "")


if __name__ == "__main__":
    unittest.main()
