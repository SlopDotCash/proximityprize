"""Exponent validation for the ZTZ beta-3 ladder probe.

Targets are n = 2^k beyond the ladder maximum n = 256 (defaults
k = 9..12).  k = 0 emitted an empty window [1, 2], "found 0
certifiable window primes", "all witnesses g = 3 ? True" and an empty
Lean Finset literal, exit 0; negative k crashed inside emit.
"""

import subprocess
import sys
import unittest
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
PROBE = ROOT / "scripts/probes/probe_ztz_beta3_ladder.py"


class ZtzBeta3Arguments(unittest.TestCase):
    def test_nonpositive_exponent_refused(self):
        for k in ("0", "-5"):
            with self.subTest(k=k):
                result = subprocess.run(
                    [sys.executable, str(PROBE), k],
                    capture_output=True, text=True, timeout=60,
                )
                self.assertNotEqual(result.returncode, 0, f"k={k}")
                self.assertNotIn("Finset literal", result.stdout)
                self.assertNotIn("Traceback", result.stderr)


if __name__ == "__main__":
    unittest.main()
