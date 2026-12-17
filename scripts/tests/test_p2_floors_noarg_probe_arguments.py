"""Argument validation for the no-argument p2 written-floors probes.

edge_scan, edge_scan2 and test_nomin take no arguments and run their
full scan at import time, so a stray argument (``--help``, a mistyped
flag, a leftover value) was silently ignored: the expensive scan ran
and exited 0 as if the argument had been honoured.
"""

import subprocess
import sys
import unittest
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
PROBE_DIR = ROOT / "scripts/probes/p2_written_floors"
PROBES = {
    "edge_scan.py": "max feasible e",
    "edge_scan2.py": "310285000",
    "test_nomin.py": "max relative loss",
}


class NoArgumentProbeTests(unittest.TestCase):
    def test_stray_arguments_refused(self):
        for probe, marker in PROBES.items():
            for args in [("--help",), ("extra",), ("2", "309950000")]:
                with self.subTest(probe=probe, args=args):
                    result = subprocess.run(
                        [sys.executable, str(PROBE_DIR / probe), *args],
                        capture_output=True, text=True, timeout=60,
                    )
                    self.assertEqual(result.returncode, 1, result.stdout)
                    self.assertIn(f"usage: {probe}", result.stderr)
                    self.assertNotIn(marker, result.stdout)
                    self.assertNotIn("Traceback", result.stderr)


if __name__ == "__main__":
    unittest.main()
