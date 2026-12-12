"""Combined-mode validation for the subset locator torus fibers probe.

``--collinear --identity`` silently ran only the identity solver and
exited 0, so a user asking for both fiber censuses got one of them
with no indication the other was dropped.  The support-4 probe already
refuses combined verify modes the same way.
"""

import subprocess
import sys
import unittest
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
PROBE = ROOT / "scripts/probes/probe_subset_locator_torus_fibers.py"


class SubsetTorusModes(unittest.TestCase):
    def test_combined_modes_refused(self):
        result = subprocess.run(
            [sys.executable, str(PROBE), "97", "16", "5",
             "--trials", "1", "--collinear", "--identity"],
            capture_output=True, text=True, timeout=120,
        )
        self.assertNotEqual(result.returncode, 0)
        self.assertEqual(result.stdout, "")
        self.assertNotIn("Traceback", result.stderr)


if __name__ == "__main__":
    unittest.main()
