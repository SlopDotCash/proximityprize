"""Argument validation for the W6 k=4 source-six CP-SAT probe.

Arguments were parsed by hand after importing ortools: pop <= 0 reached the symmetry-breaking y[0] access, non-positive/non-finite timeouts and extra arguments were accepted, and bad values tracebacked (ModuleNotFoundError where ortools is absent)."""
import subprocess
import sys
import unittest
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
PROBE = ROOT / "scripts/probes/probe_w6_kfour_sourcesix_cpsat.py"


class W6KfourSourcesixArguments(unittest.TestCase):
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
        for args in [("0",), ("-3",), ("abc",), ("14", "0"),
                     ("14", "-5"), ("14", "nan"),
                     ("14", "inf"), ("14", "10", "EXTRA")]:
            with self.subTest(args=args):
                result = self.assert_refused(*args)
                self.assertEqual(result.stdout, "")


if __name__ == "__main__":
    unittest.main()
