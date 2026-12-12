"""Argument validation for the mu128 unit-ellipsoid probe.

A missing or malformed --data file was discovered only after the
order-256 limit computation and tracebacked, duplicate --shifts
repeated a displacement check, a non-positive --bound was passed
through, and the flint import at module top blocked argument
handling where flint is absent.
"""

import subprocess
import sys
import tempfile
import unittest
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
PROBE = ROOT / "scripts/probes/probe_mu128_unit_ellipsoid.py"


class Mu128UnitArguments(unittest.TestCase):
    def assert_refused(self, *args):
        result = subprocess.run([sys.executable, "-S", str(PROBE), *args],
                                capture_output=True, text=True, timeout=30)
        self.assertNotEqual(result.returncode, 0, f"args={args}")
        self.assertEqual(result.stdout, "", f"args={args}")
        self.assertNotIn("Traceback", result.stderr, f"args={args}")

    def test_bad_arguments_refused_before_computing(self):
        with tempfile.TemporaryDirectory() as folder:
            bad = Path(folder) / "bad.json"
            bad.write_text("not json")
            empty = Path(folder) / "empty.json"
            empty.write_text("[]")
            for args in [("--data", str(Path(folder) / "missing.json")),
                         ("--data", str(bad)),
                         ("--data", str(empty)),
                         ("--shifts", "1", "1"),
                         ("--bound", "0"), ("--bound", "-1")]:
                with self.subTest(args=args):
                    self.assert_refused(*args)


if __name__ == "__main__":
    unittest.main()
