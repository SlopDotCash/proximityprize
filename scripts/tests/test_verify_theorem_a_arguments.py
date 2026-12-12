"""Argument validation for the Theorem A verification probe.

Missing/extra/non-numeric arguments tracebacked, a negative trial
count silently ran fewer centres than asked, and k outside the range
where e = 15-k leaves e-3 >= 0 crashed inside the verification.
(The valid run is long, so only the refusals are exercised here.)
"""
import subprocess
import sys
import unittest
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
PROBE = ROOT / "scripts/probes/list_inverse_theorem/verify_theoremA.py"


class VerifyTheoremAArguments(unittest.TestCase):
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
        for args in [(), ("99",), ("0",), ("13",), ("8", "-1"),
                     ("8", "1", "EXTRA"), ("x",)]:
            with self.subTest(args=args):
                result = self.assert_refused(*args)
                self.assertNotIn("ALL OK", result.stdout)


if __name__ == "__main__":
    unittest.main()
