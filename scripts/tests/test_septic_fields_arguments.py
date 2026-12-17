"""Repeated-field validation for the septic scalar projection.

``--fields control control`` ran the full layout census for the
control field twice and exited 0, doubling the work for no new
information.
"""

import subprocess
import sys
import unittest
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
PROBE = ROOT / "scripts/probes/probe_septic_scalar_projection.py"


class SepticFieldsArguments(unittest.TestCase):
    def test_repeated_field_refused(self):
        result = subprocess.run(
            [sys.executable, str(PROBE),
             "--fields", "control", "control"],
            capture_output=True, text=True, timeout=300,
        )
        self.assertNotEqual(result.returncode, 0)
        self.assertNotIn("control 29", result.stdout)
        self.assertNotIn("Traceback", result.stderr)


if __name__ == "__main__":
    unittest.main()
