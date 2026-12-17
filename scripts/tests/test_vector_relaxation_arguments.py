"""Argument validation for the vector-relaxation scan.

No arguments scanned nothing and exited 0, D=1 tracebacked on an
empty pair set, a repeated D repeated the scan, and a bogus D
tracebacked.
"""

import subprocess
import sys
import unittest
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
PROBE = ROOT / "scripts/probes/half_list_floors/vector_relaxation_scan.py"


class VectorRelaxationArguments(unittest.TestCase):
    def assert_refused(self, *args):
        result = subprocess.run([sys.executable, "-S", str(PROBE), *args],
                                capture_output=True, text=True, timeout=30)
        self.assertNotEqual(result.returncode, 0, f"args={args}")
        self.assertEqual(result.stdout, "", f"args={args}")
        self.assertNotIn("Traceback", result.stderr, f"args={args}")

    def test_bad_arguments_refused_before_scanning(self):
        for args in [(), ("1",), ("0",), ("-3",), ("4", "4"), ("x",)]:
            with self.subTest(args=args):
                self.assert_refused(*args)


if __name__ == "__main__":
    unittest.main()
