"""Argument validation for the dihedral orbit-representative generator.

a > n or n < 0 enumerated no subsets and exited 0 with an empty reps
file, n = 0 printed a bogus mask 0, a < 0 tracebacked in combinations,
and a non-integer argument tracebacked in int().
"""

import subprocess
import sys
import unittest
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
PROBE = ROOT / "scripts/probes/p1_mca_half/gen_dihedral_reps.py"


class GenDihedralRepsArguments(unittest.TestCase):
    def run_probe(self, *args):
        return subprocess.run([sys.executable, "-S", str(PROBE), *args],
                              capture_output=True, text=True, timeout=30)

    def test_out_of_domain_arguments_refused(self):
        for args in [("5", "7"), ("5", "-1"), ("0", "0"), ("-3", "1"),
                     ("x", "1"), ("5", "y")]:
            with self.subTest(args=args):
                result = self.run_probe(*args)
                self.assertNotEqual(result.returncode, 0, f"args={args}")
                self.assertEqual(result.stdout, "", f"args={args}")
                self.assertNotIn("Traceback", result.stderr, f"args={args}")

    def test_valid_arguments_still_generate_reps(self):
        result = self.run_probe("4", "2")
        self.assertEqual(result.returncode, 0, result.stderr)
        self.assertEqual(result.stdout, "3\n5\n")
        self.assertIn("2 dihedral reps", result.stderr)


if __name__ == "__main__":
    unittest.main()
