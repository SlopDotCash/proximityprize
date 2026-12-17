"""Argument validation for the unique-core syndrome z3 probe.

A negative --timeout-ms was passed to the solver (only 0 means no
timeout), and the z3 import at module top blocked argument
handling where z3 is absent.
"""

import subprocess
import sys
import unittest
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
PROBE = ROOT / "scripts/probes/probe_rate_quarter_unique_core_syndrome_signatures.py"


class UniqueCoreArguments(unittest.TestCase):
    def test_wrapped_timeout_refused(self):
        result = subprocess.run(
            [sys.executable, "-S", str(PROBE), "--timeout-ms", str(2**32)],
            capture_output=True, text=True, timeout=30)
        self.assertEqual(result.returncode, 2)
        self.assertIn("--timeout-ms must be in", result.stderr)

    def test_negative_timeout_refused(self):
        result = subprocess.run(
            [sys.executable, "-S", str(PROBE), "--timeout-ms", "-1"],
            capture_output=True, text=True, timeout=30)
        self.assertNotEqual(result.returncode, 0)
        self.assertEqual(result.stdout, "")
        self.assertNotIn("Traceback", result.stderr)


if __name__ == "__main__":
    unittest.main()
