"""Argument validation for the inv_r1 bound table.

An nmax below the first tabulated n=8 printed only the header and
exited 0; a bogus nmax tracebacked and extra arguments were
ignored.
"""

import subprocess
import sys
import unittest
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
PROBE = ROOT / "scripts/probes/list_inverse_theorem/inv_r1_bound2.py"


class InvR1Bound2Arguments(unittest.TestCase):
    def assert_refused(self, *args):
        result = subprocess.run([sys.executable, "-S", str(PROBE), *args],
                                capture_output=True, text=True, timeout=30)
        self.assertNotEqual(result.returncode, 0, f"args={args}")
        self.assertEqual(result.stdout, "", f"args={args}")
        self.assertNotIn("Traceback", result.stderr, f"args={args}")

    def test_bad_nmax_refused_before_tabulating(self):
        for args in [("7",), ("0",), ("-8",), ("x",), ("64", "extra")]:
            with self.subTest(args=args):
                self.assert_refused(*args)


if __name__ == "__main__":
    unittest.main()
