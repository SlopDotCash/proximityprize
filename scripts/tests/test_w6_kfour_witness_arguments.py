"""Argument validation for the W6 k=4 witness CP-SAT probe.

Arguments were parsed by hand after importing ortools: a typo'd mode silently fell into the maxw branch (only "zero" is checked), pop <= 0 reached the symmetry-breaking y[0] access, non-positive/non-finite timeouts and extra arguments were accepted, and bad values tracebacked (ModuleNotFoundError where ortools is absent)."""
import subprocess
import sys
import unittest
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
PROBE = ROOT / "scripts/probes/probe_w6_kfour_witness_cpsat.py"


class W6KfourWitnessArguments(unittest.TestCase):
    def run_probe(self, *args):
        return subprocess.run([sys.executable, str(PROBE), *args],
                              capture_output=True, text=True, timeout=120,
                              cwd=PROBE.parent)

    def assert_refused(self, *args):
        result = self.run_probe(*args)
        self.assertNotEqual(result.returncode, 0, result.stdout)
        self.assertNotIn("Traceback", result.stderr)
        self.assertIn("usage:", result.stderr)
        return result

    def test_invalid_arguments_refused(self):
        for args in [("0",), ("-3",), ("abc",), ("13", "bogus-mode"),
                     ("13", "zeroo"), ("13", "maxw", "0"),
                     ("13", "maxw", "-5"), ("13", "maxw", "nan"),
                     ("13", "maxw", "inf"), ("13", "maxw", "10", "EXTRA")]:
            with self.subTest(args=args):
                result = self.assert_refused(*args)
                self.assertEqual(result.stdout, "")


if __name__ == "__main__":
    unittest.main()
