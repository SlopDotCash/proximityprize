"""Repeated-cell validation for the PPC10 orbit census.

``--cell 2:3 --cell 2:3`` ran the same census twice and exited 0,
doubling the work for no new information; with the default-scale
cells (128:3 and up) that repeat is expensive.
"""

import subprocess
import sys
import unittest
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
PROBE = ROOT / "scripts/probes/probe_ppc10_orbit_census.py"


class Ppc10RepeatedCell(unittest.TestCase):
    def test_repeated_cell_refused(self):
        result = subprocess.run(
            [sys.executable, str(PROBE),
             "--cell", "2:3", "--cell", "2:3"],
            capture_output=True, text=True, timeout=120,
        )
        self.assertNotEqual(result.returncode, 0)
        self.assertNotIn("CELL", result.stdout)
        self.assertNotIn("Traceback", result.stderr)


if __name__ == "__main__":
    unittest.main()
