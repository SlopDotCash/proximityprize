"""Refuse abbreviated --controls in the pole-overlap and quarter-fibre probes."""

import subprocess
import sys
import unittest
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
PROBES = (
    ROOT / "scripts/probes/pole_overlap_refinement.py",
    ROOT / "scripts/probes/quarter_fibre_reserve.py",
)


class TestPoleQuarterControlsArguments(unittest.TestCase):
    def test_abbreviated_controls_refused(self):
        for probe in PROBES:
            for args in [("--con",), ("--c",), ("--controls=1",)]:
                with self.subTest(probe=probe.name, args=args):
                    result = subprocess.run(
                        [sys.executable, str(probe), *args],
                        capture_output=True, text=True, timeout=60,
                        cwd=probe.parent,
                    )
                    self.assertEqual(result.returncode, 2, f"args={args}")
                    self.assertEqual(result.stdout, "", f"args={args}")
                    self.assertNotIn("Traceback", result.stderr, f"args={args}")
                    self.assertIn("usage:", result.stderr, f"args={args}")


if __name__ == "__main__":
    unittest.main()
