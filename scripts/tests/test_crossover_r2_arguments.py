"""Argument validation for the order-three crossover probe.

A non-numeric JOBS tracebacked, extra arguments were silently
dropped, and a non-positive job count was handed to the capped
search unchecked. (The valid run is a long search, so only the
refusals are exercised here.)
"""
import subprocess
import sys
import unittest
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
PROBE = ROOT / "scripts/probes/fourth_order_lists/crossover_r2.py"


class CrossoverR2Arguments(unittest.TestCase):
    def run_probe(self, *args):
        return subprocess.run(
            [sys.executable, str(PROBE), *args],
            capture_output=True, text=True, timeout=60, cwd=ROOT,
        )

    def assert_refused(self, *args):
        result = self.run_probe(*args)
        self.assertNotEqual(result.returncode, 0, result.stdout)
        self.assertNotIn("Traceback", result.stderr)
        return result

    def test_invalid_arguments_refused(self):
        for args in [("abc",), ("0",), ("-2",), ("3", "EXTRA")]:
            with self.subTest(args=args):
                result = self.assert_refused(*args)
                self.assertNotIn("command:", result.stdout)


if __name__ == "__main__":
    unittest.main()
