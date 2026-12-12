"""Empty-geometry validation for the SYZ39 bad-prime probe.

For n whose band geometry is empty (n <= 6, 8, 9, 12, ...; also
n <= 0) there are no band triples to analyze, yet the probe printed
"analyzed dim_ok configs: 0; scan subset-of norm-candidates: True;
scan subset-of common-ideal-certified: True" with empty prime lists
and exited 0 — vacuous subset claims over zero configurations.
"""

import subprocess
import sys
import unittest
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
PROBE = ROOT / "scripts/probes/probe_syz39_sylvester_badprime_structure.py"


class Syz39Arguments(unittest.TestCase):
    def test_empty_band_geometry_refused(self):
        for n in ("0", "-3", "4", "12"):
            with self.subTest(n=n):
                result = subprocess.run(
                    [sys.executable, str(PROBE), n],
                    capture_output=True, text=True, timeout=60,
                )
                self.assertNotEqual(result.returncode, 0, f"n={n}")
                self.assertNotIn("dim_ok configs: 0", result.stdout)


if __name__ == "__main__":
    unittest.main()
