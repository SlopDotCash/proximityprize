"""Argument validation for the edge-matching census.

Supplying both v and --construct silently ignored v; --construct
with a negative/even m trace-backed or printed an empty
construction; v below 2 has no edges to census. The construct mode
also required z3 at import time although it never uses it.
"""

import subprocess
import sys
import unittest
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
PROBE = ROOT / "scripts/probes/probe_rate_quarter_edge_matching_z3.py"


class EdgeMatchingArguments(unittest.TestCase):
    def run_probe(self, *args):
        return subprocess.run([sys.executable, str(PROBE), *args],
                              capture_output=True, text=True, timeout=120)

    def assert_refused(self, *args):
        result = self.run_probe(*args)
        self.assertNotEqual(result.returncode, 0, f"args={args}")
        self.assertEqual(result.stdout, "", f"args={args}")
        self.assertNotIn("Traceback", result.stderr, f"args={args}")

    def test_bad_arguments_refused(self):
        for args in [("5", "--construct", "3"), ("--construct", "-3"),
                     ("--construct", "0"), ("--construct", "4"),
                     ("0",), ("1",), ("-2",)]:
            with self.subTest(args=args):
                self.assert_refused(*args)

    def test_construct_still_runs_without_z3(self):
        result = subprocess.run([sys.executable, "-S", "-O", str(PROBE), "--construct", "3"],
                                capture_output=True, text=True, timeout=60)
        self.assertEqual(result.returncode, 0, result.stderr)
        self.assertIn("construction m=3", result.stdout)


if __name__ == "__main__":
    unittest.main()
