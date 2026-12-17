"""Argument validation for the second-order continuum probe.

A rate denominator outside the tabulated guesses (e.g. 3) died with a
KeyError, den=0 / m=0 with ZeroDivisionError, d<=0 and m<0 inside the
prefix table, missing/non-integer arguments tracebacked, and extra
arguments were silently ignored while a result was printed.  A bad m
later in the list also printed the earlier results before crashing.
"""
import subprocess
import sys
import unittest
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
PROBE = ROOT / "scripts/probes/sponsor_regime/so_continuum.py"


class SoContinuumArguments(unittest.TestCase):
    def run_probe(self, *args):
        return subprocess.run([sys.executable, str(PROBE), *args],
                              capture_output=True, text=True, timeout=120,
                              cwd=PROBE.parent)

    def assert_refused(self, *args):
        result = self.run_probe(*args)
        self.assertNotEqual(result.returncode, 0, result.stdout)
        self.assertNotIn("Traceback", result.stderr)
        self.assertNotIn("best W=", result.stdout)
        return result

    def test_invalid_arguments_refused(self):
        for args in [("2", "3", "10"), ("2", "0", "10"), ("2", "32", "10"),
                     ("0", "2", "10"), ("-1", "2", "10"), ("2", "2", "0"),
                     ("2", "2", "-5"), ("2", "2", ""), ("2", "2", "10,"),
                     ("2", "2", "10,0"), ("x", "2", "10"), ("2", "2"),
                     ("2", "2", "10", "extra")]:
            with self.subTest(args=args):
                self.assert_refused(*args)

    def test_valid_run_still_works(self):
        result = self.run_probe("2", "2", "10")
        self.assertEqual(result.returncode, 0, result.stderr)
        self.assertIn("d=2 rate=1/2 m=10: best W=3", result.stdout)


if __name__ == "__main__":
    unittest.main()
