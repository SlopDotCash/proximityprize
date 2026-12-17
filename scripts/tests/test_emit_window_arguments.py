"""Argument validation for the p2 written-floors window emitter.

A negative value-degree drop failed only as a bare level assertion
after searching, bogus/duplicate range entries tracebacked or
repeated work, and a prefix that is not a Lean identifier would be
emitted verbatim into invalid Lean definitions.
"""

import subprocess
import sys
import unittest
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
PROBE = ROOT / "scripts/probes/p2_written_floors/emit_window.py"
BASE = ("2", "100", "256")


class EmitWindowArguments(unittest.TestCase):
    def assert_refused(self, *args):
        result = subprocess.run([sys.executable, "-S", str(PROBE), *args],
                                capture_output=True, text=True, timeout=30)
        self.assertNotEqual(result.returncode, 0, f"args={args}")
        self.assertEqual(result.stdout, "", f"args={args}")
        self.assertNotIn("Traceback", result.stderr, f"args={args}")

    def test_invalid_window_inputs(self):
        for args in [("0", "310285000", "256", "X"),
                     ("-1", "310285000", "256", "X"),
                     ("2", "-1", "256", "X"),
                     ("2", "310285000", "0", "X"),
                     ("2", "310285000", "256", "X", "--pmax", "-1"),
                     ("2", "500000000", "256", "X"),
                     (*BASE, "Foo", "--r1", "0"),
                     (*BASE, "Foo", "--pmax", "0", "--r1", "2", "--r2", "1")]:
            with self.subTest(args=args):
                self.assert_refused(*args)

    def test_small_certificate_is_identical_under_optimization(self):
        command = ["-S", str(PROBE), *BASE, "Tiny", "--pmax", "0",
                   "--r1", "2", "--r2", "3"]
        rows = []
        for flags in ([], ["-O"]):
            result = subprocess.run([sys.executable, *flags, *command],
                                    capture_output=True, text=True, timeout=30)
            self.assertEqual(result.returncode, 0, result.stderr)
            self.assertIn("def TinyPrim", result.stdout)
            rows.append(result.stdout)
        self.assertEqual(rows[0], rows[1])

    def test_bad_arguments_refused_before_searching(self):
        for args in [(*BASE, "Foo", "--dv1", "-1"),
                     (*BASE, "Foo", "--dv2", "-1"),
                     (*BASE, "foo-bar"), (*BASE, "9foo"), (*BASE, ""),
                     (*BASE, "Foo", "--r1", "bogus"),
                     (*BASE, "Foo", "--r1", "19,19"),
                     (*BASE, "Foo", "--r2", "24:20"),
                     (*BASE, "Foo", "--u2", "0,-1")]:
            with self.subTest(args=args):
                self.assert_refused(*args)


if __name__ == "__main__":
    unittest.main()
