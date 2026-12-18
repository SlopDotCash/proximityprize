"""Duplicate flags must be refused, not silently accepted.

Plain ``store_true`` accepts a flag twice, so a duplicated flag in a
scripted invocation is indistinguishable from a single deliberate one.
"""
from pathlib import Path
import subprocess
import sys
import unittest

SCRIPT = Path(__file__).resolve().parents[1] / "probes" / "probe_prize_comparison.py"


def run(*args):
    return subprocess.run([sys.executable, str(SCRIPT), *args],
                          capture_output=True, text=True, timeout=120)


class DuplicateFlagTests(unittest.TestCase):
    def test_duplicate_flags_are_refused(self):
        for args in [('--json', '--json'), ('--check-history', '--check-history')]:
            with self.subTest(args=args):
                result = run(*args)
                self.assertEqual(result.returncode, 2,
                                 result.stdout + result.stderr)
                self.assertIn("may only be given once", result.stderr)

    def test_abbreviated_flag_is_refused(self):
        result = run("--jso")
        self.assertEqual(result.returncode, 2, result.stdout + result.stderr)

    def test_help_still_works(self):
        self.assertEqual(run("--help").returncode, 0)


if __name__ == "__main__":
    unittest.main()
