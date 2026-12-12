"""Depth validation for the #466 G91 unordered-core census.

The census enumerates endpoint multisets of size --depth (default 5).
--depth 0 enumerated the single empty multiset and reported
ordered_orbits=-1 / multiset_orbits=-1 (the not-divisible sentinel)
with exit 0: negative orbit counts for a depth the probe never meant
to run.
"""

import subprocess
import sys
import unittest
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
PROBE = ROOT / "scripts/probes/probe_466_g91_depth5_unordered_core.py"


class G91DepthArguments(unittest.TestCase):
    def test_nonpositive_depth_refused(self):
        for depth in ("0", "-1"):
            with self.subTest(depth=depth):
                result = subprocess.run(
                    [sys.executable, str(PROBE), "--depth", depth,
                     "--cell", "16,97"],
                    capture_output=True, text=True, timeout=60,
                )
                self.assertNotEqual(result.returncode, 0)
                self.assertNotIn("orbits=-1", result.stdout)


if __name__ == "__main__":
    unittest.main()
