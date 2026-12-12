"""Repeated-field validation for the quarter opposite-pairs census.

``--fields 97 97`` ran the full opposite-pairs census for the same
field twice and exited 0, doubling the work for no new information.
The septic scalar projection already refuses repeated fields.
"""

import subprocess
import sys
import unittest
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
PROBE = ROOT / "scripts/probes/probe_quarter_opposite_pairs.py"


class QuarterOppositeFields(unittest.TestCase):
    def test_repeated_field_refused(self):
        result = subprocess.run(
            [sys.executable, str(PROBE), "--fields", "97", "97"],
            capture_output=True, text=True, timeout=300,
        )
        self.assertNotEqual(result.returncode, 0)
        self.assertNotIn("relations", result.stdout)
        self.assertNotIn("Traceback", result.stderr)


if __name__ == "__main__":
    unittest.main()
