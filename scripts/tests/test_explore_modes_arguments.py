"""Argument validation for the sponsor-ceiling mode explorer.

An unknown mode printed the header and exited 0 having counted
nothing; extra arguments were dropped; t outside [0, M-2] crashed in
comb() after the header; a weights list of the wrong length was
accepted as a different top-node weighting.
"""
import subprocess
import sys
import unittest
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
PROBE = ROOT / "scripts/probes/sponsor_ceilings/explore_modes.py"


class ExploreModesArguments(unittest.TestCase):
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
        for args in [("bogus", "4", "2"), ("one", "4", "2", "EXTRA"),
                     ("one", "4", "99"), ("one", "1", "0"), ("one", "x", "2"),
                     ("two", "4", "2", "1,2"), ("two", "4", "2", "0,0,0"),
                     ("two", "4", "2", "1,-1,1")]:
            with self.subTest(args=args):
                result = self.assert_refused(*args)
                self.assertNotIn("best", result.stdout)

    def test_valid_modes_still_run(self):
        for args in [("one", "4", "2"), ("two", "4", "2"), ("two", "4", "2", "1,2,1")]:
            with self.subTest(args=args):
                result = self.run_probe(*args)
                self.assertEqual(result.returncode, 0, result.stderr)
                self.assertIn("best", result.stdout)


if __name__ == "__main__":
    unittest.main()
