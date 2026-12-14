"""Argument-validation tests for probe_rate_quarter_support3_hillclimb.py.

With --restarts 0 the search evaluated nothing, and with --steps 0 the
initial score was never recorded (recording happens inside the step
loop); both printed "final_best=-1 data=None" with exit 0, as if a search
had run and found nothing.  Such invocations must be refused.
"""
from pathlib import Path
import subprocess
import sys
import unittest

PROBE = (Path(__file__).resolve().parents[1] / "probes"
         / "probe_rate_quarter_support3_hillclimb.py")


class Support3HillclimbArguments(unittest.TestCase):
    def run_probe(self, *args):
        return subprocess.run([sys.executable, str(PROBE), *args],
                              capture_output=True, text=True, timeout=60)

    def test_valid_search_runs(self):
        result = self.run_probe("--restarts", "1", "--steps", "1")
        self.assertEqual(result.returncode, 0, result.stderr)
        self.assertIn("final_best=0", result.stdout)

    def test_empty_searches_refused_without_output(self):
        cases = [
            ("--restarts", "0", "--steps", "10"),
            ("--restarts", "2", "--steps", "0"),
            ("--restarts", "-1"),
            ("--steps", "-5"),
        ]
        for args in cases:
            with self.subTest(args=args):
                result = self.run_probe(*args)
                self.assertNotEqual(result.returncode, 0)
                self.assertEqual(result.stdout, "")

    def test_abbreviated_long_options_refused(self):
        cases = [
            ("--re", "1", "--steps", "1"),
            ("--r", "1", "--steps", "1"),
            ("--st", "1", "--restarts", "1"),
            ("--se", "1", "--restarts", "1", "--steps", "1"),
        ]
        for args in cases:
            with self.subTest(args=args):
                result = self.run_probe(*args)
                self.assertNotEqual(result.returncode, 0)
                self.assertIn("unrecognized arguments", result.stderr)
                self.assertEqual(result.stdout, "")
                self.assertNotIn("Traceback", result.stderr)


if __name__ == "__main__":
    unittest.main()
